//! Active request identity and atomic cancellation/commit per transport.

use crate::wire::MAX_ID;
use rustmath::Cancellation;
use serde_json::Value;
use std::{collections::BTreeMap, io, sync::Mutex};

pub(crate) const MAX_PENDING: usize = 16;

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(crate) enum Id {
    Number(i64),
    #[cfg(feature = "streamable-http")]
    Http(u64),
    Text(String),
}

pub(crate) fn id(value: &Value) -> Option<Id> {
    if let Some(n) = value.as_i64() {
        Some(Id::Number(n))
    } else {
        value
            .as_str()
            .filter(|s| s.len() <= MAX_ID)
            .map(|s| Id::Text(s.to_owned()))
    }
}

#[derive(Default)]
pub(crate) struct Active(Mutex<BTreeMap<Id, Cancellation>>);
impl Active {
    pub(crate) fn begin(&self, key: &Id) -> io::Result<Option<Cancellation>> {
        let mut map = self
            .0
            .lock()
            .map_err(|_| io::Error::other("request state"))?;
        if map.contains_key(key) {
            return Ok(None);
        }
        let token = Cancellation::default();
        map.insert(key.clone(), token.clone());
        Ok(Some(token))
    }
    pub(crate) fn cancel(&self, key: &Id) -> io::Result<()> {
        let map = self
            .0
            .lock()
            .map_err(|_| io::Error::other("request state"))?;
        if let Some(token) = map.get(key) {
            token.cancel()
        }
        Ok(())
    }
    pub(crate) fn finish(&self, key: &Id, commit: impl FnOnce()) -> io::Result<bool> {
        let mut map = self
            .0
            .lock()
            .map_err(|_| io::Error::other("request state"))?;
        if map.remove(key).is_some_and(|c| !c.is_cancelled()) {
            commit();
            return Ok(true);
        }
        Ok(false)
    }
}
