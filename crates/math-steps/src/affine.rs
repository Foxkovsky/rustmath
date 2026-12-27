//! Localized explanations for the checked affine route. The marked
//! operand becomes an independent math span, including in RTL text.

use crate::Locale;
use math_tutor::{Answer, Move};

#[derive(Debug, Clone, Copy)]
pub struct Caption {
    pub title: &'static str,
    pub why: &'static str,
}

#[derive(Debug, Clone, Copy)]
pub struct Labels {
    pub method: &'static str,
    pub certified: &'static str,
    simplify: Caption,
    exchange: Caption,
    add: Caption,
    divide: Caption,
    isolated: Caption,
    all: Caption,
    empty: Caption,
    crossing: &'static str,
    coincident: &'static str,
    parallel: &'static str,
}

impl Labels {
    pub fn operation(&self, action: &Move) -> Caption {
        match action {
            Move::Simplify => self.simplify,
            Move::Exchange => self.exchange,
            Move::Add { .. } => self.add,
            Move::Divide { .. } => self.divide,
        }
    }

    pub fn conclusion(&self, answer: &Answer) -> Caption {
        match answer {
            Answer::Unique { .. } => self.isolated,
            Answer::AllReals => self.all,
            Answer::Empty => self.empty,
        }
    }

    pub fn graph(&self, answer: &Answer) -> &'static str {
        match answer {
            Answer::Unique { .. } => self.crossing,
            Answer::AllReals => self.coincident,
            Answer::Empty => self.parallel,
        }
    }
}

const fn caption(title: &'static str, why: &'static str) -> Caption {
    Caption { title, why }
}

pub fn labels(locale: Locale) -> &'static Labels {
    match locale {
        Locale::En => &EN,
        Locale::Ru => &RU,
        Locale::Fr => &FR,
        Locale::Es => &ES,
        Locale::De => &DE,
        Locale::Ar => &AR,
        Locale::Zh => &ZH,
        Locale::Pt => &PT,
    }
}

const EN: Labels = Labels {
    method: "Linear equation",
    certified: "Certified",
    simplify: caption(
        "Simplify both sides",
        "Collect like terms without changing the value of either side.",
    ),
    exchange: caption(
        "Swap the sides",
        "An equality still holds when you read it in the other direction.",
    ),
    add: caption(
        "Add {value} to both sides",
        "Adding the same expression to both sides preserves equality. Subtract it to undo this step.",
    ),
    divide: caption(
        "Divide both sides by {value}",
        "The divisor is nonzero. Multiplying both sides by it restores the previous equation.",
    ),
    isolated: caption(
        "The variable is isolated",
        "The variable now equals a single number. Substituting it into the original equation gives equal values.",
    ),
    all: caption(
        "Every real number is a solution",
        "The variable cancels and the remaining equality is always true.",
    ),
    empty: caption(
        "There are no solutions",
        "The variable cancels and the two numbers are different.",
    ),
    crossing: "The two sides agree at the intersection",
    coincident: "The two lines coincide",
    parallel: "The parallel lines have no intersection",
};
const RU: Labels = Labels {
    method: "Линейное уравнение",
    certified: "Доказано",
    simplify: caption(
        "Упростим обе части",
        "Приведём подобные слагаемые. Значение каждой части сохранится.",
    ),
    exchange: caption(
        "Поменяем части местами",
        "Равенство остаётся верным, если поменять местами левую и правую части.",
    ),
    add: caption(
        "Прибавим к обеим частям {value}",
        "Если прибавить к обеим частям одно и то же выражение, равенство сохранится. Обратный шаг — вычесть его.",
    ),
    divide: caption(
        "Разделим обе части на {value}",
        "Делитель отличен от нуля. Умножив на него обе части, получим предыдущее уравнение.",
    ),
    isolated: caption(
        "Получили значение переменной",
        "Переменная равна одному числу. При подстановке этого числа в исходное уравнение обе части равны.",
    ),
    all: caption(
        "Подходит любое действительное число",
        "Переменная сократилась. Осталось верное числовое равенство.",
    ),
    empty: caption(
        "Решений нет",
        "Переменная сократилась. В левой и правой частях остались разные числа.",
    ),
    crossing: "В точке пересечения значения обеих частей равны",
    coincident: "Прямые совпадают",
    parallel: "Параллельные прямые не пересекаются",
};
const ES: Labels = Labels {
    method: "Ecuación lineal",
    certified: "Certificado",
    simplify: caption(
        "Simplifica ambos miembros",
        "Agrupa los términos semejantes sin cambiar el valor de cada miembro.",
    ),
    exchange: caption(
        "Intercambia los miembros",
        "Al intercambiar los dos miembros se mantiene la igualdad.",
    ),
    add: caption(
        "Suma {value} a ambos miembros",
        "Sumar la misma expresión a ambos miembros conserva la igualdad. Para deshacer el paso, réstala.",
    ),
    divide: caption(
        "Divide ambos miembros entre {value}",
        "El divisor no es cero. Multiplica los dos miembros por él para recuperar la ecuación anterior.",
    ),
    isolated: caption(
        "La incógnita está despejada",
        "La incógnita tiene un único valor. Al sustituirlo en la ecuación inicial, los dos miembros son iguales.",
    ),
    all: caption(
        "Todo número real es solución",
        "La incógnita se cancela y queda una igualdad numérica verdadera.",
    ),
    empty: caption(
        "No hay soluciones",
        "La incógnita se cancela y quedan dos números distintos.",
    ),
    crossing: "Los dos miembros tienen el mismo valor en el punto de corte",
    coincident: "Las rectas coinciden",
    parallel: "Las rectas paralelas distintas no se cortan",
};
const FR: Labels = Labels {
    method: "Équation linéaire",
    certified: "Certifié",
    simplify: caption(
        "Simplifie les deux membres",
        "Regroupe les termes semblables en conservant la valeur de chaque membre.",
    ),
    exchange: caption(
        "Intervertis les deux membres",
        "L’égalité reste vraie quand on échange les deux membres.",
    ),
    add: caption(
        "Ajoute {value} aux deux membres",
        "Ajouter la même expression aux deux membres conserve l’égalité. On peut ensuite la soustraire pour revenir en arrière.",
    ),
    divide: caption(
        "Divise les deux membres par {value}",
        "Le diviseur est non nul. Multiplier les deux membres par ce nombre redonne l’équation précédente.",
    ),
    isolated: caption(
        "L’inconnue est isolée",
        "L’inconnue a une seule valeur. En la remplaçant dans l’équation de départ, les deux membres sont égaux.",
    ),
    all: caption(
        "Tout réel est solution",
        "L’inconnue disparaît et il reste une égalité numérique vraie.",
    ),
    empty: caption(
        "Il n’y a pas de solution",
        "L’inconnue disparaît et il reste deux nombres différents.",
    ),
    crossing: "Les deux membres ont la même valeur au point d’intersection",
    coincident: "Les droites sont confondues",
    parallel: "Les droites parallèles distinctes ne se coupent pas",
};
const DE: Labels = Labels {
    method: "Lineare Gleichung",
    certified: "Geprüft",
    simplify: caption(
        "Vereinfache beide Seiten",
        "Fasse gleichartige Terme zusammen. Der Wert jeder Seite bleibt dabei gleich.",
    ),
    exchange: caption(
        "Vertausche die Seiten",
        "Die Gleichheit bleibt beim Vertauschen der Seiten erhalten.",
    ),
    add: caption(
        "Addiere auf beiden Seiten {value}",
        "Die gleiche Addition auf beiden Seiten erhält die Gleichheit. Durch Subtraktion desselben Terms lässt sich der Schritt rückgängig machen.",
    ),
    divide: caption(
        "Teile beide Seiten durch {value}",
        "Der Divisor ist ungleich null. Durch Multiplikation beider Seiten mit dem Divisor erhältst du die vorherige Gleichung.",
    ),
    isolated: caption(
        "Die Variable steht allein",
        "Die Variable hat genau einen Wert. Eingesetzt in die Ausgangsgleichung ergibt er auf beiden Seiten denselben Wert.",
    ),
    all: caption(
        "Jede reelle Zahl ist eine Lösung",
        "Die Variable fällt weg und es bleibt eine wahre Zahlengleichung.",
    ),
    empty: caption(
        "Es gibt keine Lösung",
        "Die Variable fällt weg und es bleiben zwei verschiedene Zahlen.",
    ),
    crossing: "Am Schnittpunkt haben beide Seiten denselben Wert",
    coincident: "Die Geraden fallen zusammen",
    parallel: "Die verschiedenen parallelen Geraden schneiden sich nicht",
};
const AR: Labels = Labels {
    method: "معادلة خطية",
    certified: "تمّ التحقّق",
    simplify: caption(
        "بسّط طرفي المعادلة",
        "اجمع الحدود المتشابهة من دون تغيير قيمة أيّ من الطرفين.",
    ),
    exchange: caption(
        "بدّل بين طرفي المعادلة",
        "تبقى المساواة صحيحة عند تبديل الطرف الأيمن بالطرف الأيسر.",
    ),
    add: caption(
        "أضف {value} إلى الطرفين",
        "إضافة التعبير نفسه إلى الطرفين تحفظ المساواة. يمكن طرحه للعودة إلى المعادلة السابقة.",
    ),
    divide: caption(
        "اقسم الطرفين على {value}",
        "المقسوم عليه لا يساوي صفرًا. ضرب الطرفين فيه يعيد المعادلة السابقة.",
    ),
    isolated: caption(
        "أصبح المجهول وحده في أحد الطرفين",
        "للمجهول قيمة واحدة. عند التعويض بها في المعادلة الأصلية يتساوى الطرفان.",
    ),
    all: caption(
        "كل عدد حقيقي حلّ للمعادلة",
        "بعد حذف حدود المجهول تبقى مساواة عددية صحيحة.",
    ),
    empty: caption("لا حلّ للمعادلة", "بعد حذف حدود المجهول يبقى عددان مختلفان."),
    crossing: "عند نقطة التقاطع تتساوى قيمتا الطرفين",
    coincident: "المستقيمان منطبقان",
    parallel: "المستقيمان المتوازيان لا يتقاطعان",
};
const ZH: Labels = Labels {
    method: "一元一次方程",
    certified: "已验证",
    simplify: caption("化简等式两边", "合并同类项，等式两边各自的值保持不变。"),
    exchange: caption("交换等式的左右两边", "交换等式的左右两边，等式仍然成立。"),
    add: caption(
        "等式两边同时加上{value}",
        "等式两边加上同一个式子，等式仍然成立。同时减去这个式子就能回到上一步。",
    ),
    divide: caption(
        "等式两边同时除以{value}",
        "除数不为零。两边同时乘以这个数，就能得到上一步的方程。",
    ),
    isolated: caption(
        "等式的一边只剩下未知数",
        "未知数只有一个取值。把这个值代入原方程，两边的值相等。",
    ),
    all: caption(
        "任意实数都是方程的解",
        "消去未知数后，得到一个成立的数字等式。",
    ),
    empty: caption("方程无解", "消去未知数后，两边是不同的数。"),
    crossing: "在交点处，等式两边的值相等",
    coincident: "两条直线重合",
    parallel: "两条平行直线没有交点",
};
const PT: Labels = Labels {
    method: "Equação do 1º grau",
    certified: "Verificado",
    simplify: caption(
        "Simplifique os dois membros",
        "Agrupe os termos semelhantes sem alterar o valor de cada membro.",
    ),
    exchange: caption(
        "Troque os membros de lugar",
        "A igualdade continua válida ao trocar os membros de lugar.",
    ),
    add: caption(
        "Some {value} aos dois membros",
        "Somar a mesma expressão aos dois membros preserva a igualdade. Para voltar à etapa anterior, subtraia essa expressão.",
    ),
    divide: caption(
        "Divida os dois membros por {value}",
        "O divisor é diferente de zero. Multiplique os dois membros por ele para recuperar a equação anterior.",
    ),
    isolated: caption(
        "A incógnita está isolada",
        "A incógnita tem um único valor. Ao substituí-lo na equação inicial, os dois membros ficam iguais.",
    ),
    all: caption(
        "Qualquer número real é solução",
        "A incógnita se cancela e resta uma igualdade numérica verdadeira.",
    ),
    empty: caption(
        "A equação não tem solução",
        "A incógnita se cancela e restam dois números diferentes.",
    ),
    crossing: "Os dois membros têm o mesmo valor no ponto de interseção",
    coincident: "As retas coincidem",
    parallel: "As retas paralelas distintas não se cruzam",
};
