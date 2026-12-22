module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

namespace Oqp15TwoQutritAppt.Core
open scoped BigOperators

/-!
  Спектральное ядро OQP 15 для двух кутритов.
  Все спектры перечисляются в невозрастающем порядке.
  Допускаются ненормированные представители лучей.
-/

@[ext]
structure S where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  g : ℝ
  h : ℝ
  i : ℝ

def Sorted (s : S) : Prop :=
  s.b ≤ s.a ∧ s.c ≤ s.b ∧ s.d ≤ s.c ∧
  s.e ≤ s.d ∧ s.f ≤ s.e ∧ s.g ≤ s.f ∧
  s.h ≤ s.g ∧ s.i ≤ s.h ∧ 0 ≤ s.i

def mass (s : S) : ℝ :=
  s.a + s.b + s.c + s.d + s.e +
  s.f + s.g + s.h + s.i

def purity (s : S) : ℝ :=
  s.a^2 + s.b^2 + s.c^2 + s.d^2 + s.e^2 +
  s.f^2 + s.g^2 + s.h^2 + s.i^2

def pairing (s w : S) : ℝ :=
  s.a*w.a + s.b*w.b + s.c*w.c +
  s.d*w.d + s.e*w.e + s.f*w.f +
  s.g*w.g + s.h*w.h + s.i*w.i

def scale (r : ℝ) (s : S) : S :=
  ⟨r*s.a, r*s.b, r*s.c, r*s.d, r*s.e,
   r*s.f, r*s.g, r*s.h, r*s.i⟩

def plus (s t : S) : S :=
  ⟨s.a+t.a, s.b+t.b, s.c+t.c,
   s.d+t.d, s.e+t.e, s.f+t.f,
   s.g+t.g, s.h+t.h, s.i+t.i⟩

/- Общие вспомогательные леммы. -/

private theorem vanish {x : ℝ} (h : x^2 ≤ 0) :
    x = 0 := by
  have he : x^2 = 0 := le_antisymm h (sq_nonneg x)
  rw [pow_two] at he
  rcases mul_eq_zero.mp he with hz | hz
  · exact hz
  · exact hz

private theorem plateau8
    {a b c d e f g h : ℝ}
    (h1 : b ≤ a) (h2 : c ≤ b)
    (h3 : d ≤ c) (h4 : e ≤ d)
    (h5 : f ≤ e) (h6 : g ≤ f)
    (h7 : h ≤ g) (he : a = h) :
    b = a ∧ c = a ∧ d = a ∧ e = a ∧
    f = a ∧ g = a ∧ h = a := by
  have hca := h2.trans h1
  have hda := h3.trans hca
  have hea := h4.trans hda
  have hfa := h5.trans hea
  have hga := h6.trans hfa
  have hag := he.le.trans h7
  have haf := hag.trans h6
  have hae := haf.trans h5
  have had := hae.trans h4
  have hac := had.trans h3
  have hab := hac.trans h2
  exact ⟨le_antisymm h1 hab,
    le_antisymm hca hac,
    le_antisymm hda had,
    le_antisymm hea hae,
    le_antisymm hfa haf,
    le_antisymm hga hag,
    he.symm⟩

/- Две формы Хильдебранда с общим множителем 1/2. -/

def form (a b c x y z u v w : ℝ) : ℝ :=
  a*u^2 + b*v^2 + c*w^2 -
  x*u*v - y*u*w - z*v*w

def Pos3 (q : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ u v w : ℝ, 0 ≤ q u v w

def quad (s : S) : ℝ → ℝ → ℝ → ℝ :=
  form s.i s.g s.d
    (s.a-s.h) (s.b-s.f) (s.c-s.e)

def swap67 (s : S) : S :=
  ⟨s.a, s.b, s.c, s.d, s.e,
   s.g, s.f, s.h, s.i⟩

def H (s : S) : Prop :=
  Sorted s ∧ Pos3 (quad s) ∧ Pos3 (quad (swap67 s))

def detL (s : S) : ℝ :=
  8*s.i*s.g*s.d -
  2*s.i*(s.c-s.e)^2 -
  2*s.g*(s.b-s.f)^2 -
  2*s.d*(s.a-s.h)^2 -
  2*(s.a-s.h)*(s.b-s.f)*(s.c-s.e)

/- Две линейные строки из векторов (1,1,0) и (3,2,1). -/

def rowA (s : S) : ℝ :=
  s.g + s.h + s.i - s.a

def rowB (s : S) : ℝ :=
  s.d + 2*s.e + 3*s.f + 4*s.g +
  6*s.h + 9*s.i - 6*s.a - 3*s.b - 2*s.c

theorem two_rows (s : S) (hs : H s) :
    0 ≤ rowA s ∧ 0 ≤ rowB s := by
  have ha := hs.2.1 1 1 0
  have hb := hs.2.1 3 2 1
  dsimp [quad, form] at ha hb
  constructor
  · unfold rowA
    linear_combination ha
  · unfold rowB
    linear_combination hb

/-!
  Разности Вейля и положительный полиномиальный сертификат.
-/

def gaps (s : S) : S :=
  ⟨s.a-s.b, s.b-s.c, s.c-s.d,
   s.d-s.e, s.e-s.f, s.f-s.g,
   s.g-s.h, s.h-s.i, s.i⟩

def expandGaps (z : S) : S :=
  ⟨z.a+z.b+z.c+z.d+z.e+z.f+z.g+z.h+z.i,
   z.b+z.c+z.d+z.e+z.f+z.g+z.h+z.i,
   z.c+z.d+z.e+z.f+z.g+z.h+z.i,
   z.d+z.e+z.f+z.g+z.h+z.i,
   z.e+z.f+z.g+z.h+z.i,
   z.f+z.g+z.h+z.i,
   z.g+z.h+z.i,
   z.h+z.i,
   z.i⟩

theorem restore (s : S) : expandGaps (gaps s) = s := by
  apply S.ext <;> dsimp [expandGaps, gaps] <;> ring

def multA (z : S) : ℝ :=
  520*z.a + 400*z.h + 720*z.i

def multB (z : S) : ℝ :=
  97*z.b + 115*(z.c+z.d+z.e+z.f+z.g)

/- Явное положительное разложение остатка. -/

private def positiveCertificate (z : S) : ℝ :=
  z.a * (232*z.b + 510*z.c + 680*z.d +
    850*z.e + 1020*z.f + 670*z.g + 30*z.h) +
  z.b * (2*z.b + 700*z.c + 943*z.d +
    1089*z.e + 1138*z.f + 1090*z.g +
    213*z.h + 2*z.i) +
  z.c * (214*z.c + 823*z.d + 1103*z.e +
    1268*z.f + 1318*z.g + 273*z.h + 70*z.i) +
  z.d * (89*z.d + 628*z.e + 963*z.f +
    1183*z.g + 423*z.h + 390*z.i) +
  z.e * (19*z.e + 543*z.f + 933*z.g +
    573*z.h + 710*z.i) +
  z.f * (4*z.f + 568*z.g + 723*z.h + 1030*z.i) +
  z.g * (44*z.g + 473*z.h + 630*z.i) +
  z.h * (199*z.h + 1040*z.i)

private theorem certificate_identity (z : S) :
    5 * (17 * mass (expandGaps z)^2 -
         121 * purity (expandGaps z)) -
    rowA (expandGaps z) * multA z -
    rowB (expandGaps z) * multB z -
    ((expandGaps z).b - (expandGaps z).i)^2 =
    positiveCertificate z := by
  dsimp [mass, purity, rowA, rowB,
    multA, multB, expandGaps, positiveCertificate]
  ring

theorem coefficient_certificate
    (z : S)
    (ha : 0 ≤ z.a) (hb : 0 ≤ z.b)
    (hc : 0 ≤ z.c) (hd : 0 ≤ z.d)
    (he : 0 ≤ z.e) (hf : 0 ≤ z.f)
    (hg : 0 ≤ z.g) (hh : 0 ≤ z.h)
    (hi : 0 ≤ z.i) :
    0 ≤
      5 * (17 * mass (expandGaps z)^2 -
           121 * purity (expandGaps z)) -
      rowA (expandGaps z) * multA z -
      rowB (expandGaps z) * multB z -
      ((expandGaps z).b - (expandGaps z).i)^2 := by
  rw [certificate_identity]
  unfold positiveCertificate
  positivity

theorem purity_stability_rows
    (s : S) (hs : Sorted s)
    (ha : 0 ≤ rowA s) (hb : 0 ≤ rowB s) :
    rowA s ^ 2 + (s.b-s.i)^2 ≤
      5 * (17 * mass s ^ 2 - 121 * purity s) := by
  rcases hs with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  have hc := coefficient_certificate (gaps s)
    (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)
    (sub_nonneg.mpr h5) (sub_nonneg.mpr h6)
    (sub_nonneg.mpr h7) (sub_nonneg.mpr h8) h9
  rw [restore] at hc
  have hm : rowA s ≤ multA (gaps s) := by
    dsimp [rowA, multA, gaps]
    linear_combination
      521 * h1 + h2 + h3 + h4 + h5 + h6 +
      399 * h8 + 718 * h9
  have hn : 0 ≤ multB (gaps s) := by
    dsimp [multB, gaps]
    linear_combination
      97 * h2 + 115 * h3 + 115 * h4 +
      115 * h5 + 115 * h6 + 115 * h7
  have hma := mul_nonneg ha (sub_nonneg.mpr hm)
  have hnb := mul_nonneg hb hn
  linear_combination hc + hma + hnb

theorem purity_stability (s : S) (hs : H s) :
    rowA s ^ 2 + (s.b-s.i)^2 ≤
      5 * (17 * mass s ^ 2 - 121 * purity s) := by
  obtain ⟨ha,hb⟩ := two_rows s hs
  exact purity_stability_rows s hs.1 ha hb

theorem homogeneous_purity (s : S) (hs : H s) :
    121 * purity s ≤ 17 * mass s ^ 2 := by
  have hc := purity_stability s hs
  have hn := add_nonneg (sq_nonneg (rowA s))
    (sq_nonneg (s.b-s.i))
  linarith only [hc, hn]

theorem purity_bound (s : S) (hs : H s)
    (ht : mass s = 1) :
    purity s ≤ 17/121 := by
  have hc := homogeneous_purity s hs
  rw [ht] at hc
  linarith only [hc]

def peak : S :=
  ⟨3/11, 1/11, 1/11, 1/11, 1/11,
   1/11, 1/11, 1/11, 1/11⟩

theorem peak_feasible :
    H peak ∧ mass peak = 1 ∧ purity peak = 17/121 := by
  have hq : Pos3 (quad peak) := by
    intro u v w
    calc
      0 ≤ ((u-v)^2 + w^2)/11 := by positivity
      _ = quad peak u v w := by
        dsimp [quad, form, peak]
        ring
  have hswap : swap67 peak = peak := rfl
  have hqs : Pos3 (quad (swap67 peak)) := by
    rw [hswap]
    exact hq
  exact ⟨⟨by norm_num [Sorted, peak], hq, hqs⟩,
    by norm_num [peak, mass],
    by norm_num [peak, purity]⟩

theorem unique_peak (s : S) (hs : H s)
    (ht : mass s = 1) :
    purity s = 17/121 ↔ s = peak := by
  constructor
  · intro hp
    have hc := purity_stability s hs
    rw [ht, hp] at hc
    have hA : rowA s = 0 := by
      apply vanish
      linear_combination hc + sq_nonneg (s.b-s.i)
    have hB : s.b = s.i := by
      apply sub_eq_zero.mp
      apply vanish
      linear_combination hc + sq_nonneg (rowA s)
    obtain ⟨_,h2,h3,h4,h5,h6,h7,h8,_⟩ := hs.1
    obtain ⟨ec,ed,ee,ef,eg,eh,ei⟩ :=
      plateau8 h2 h3 h4 h5 h6 h7 h8 hB
    simp only [mass, ec, ed, ee, ef, eg, eh, ei] at ht
    simp only [rowA, eg, eh, ei] at hA
    have ea : s.a = 3/11 := by
      linarith only [ht,hA]
    have eb : s.b = 1/11 := by
      linarith only [ht,hA]
    apply S.ext
    · exact ea
    · exact eb
    · exact ec.trans eb
    · exact ed.trans eb
    · exact ee.trans eb
    · exact ef.trans eb
    · exact eg.trans eb
    · exact eh.trans eb
    · exact ei.trans eb
  · rintro rfl
    exact peak_feasible.2.2

/-!
  Вырожденная граница.
  Первый результат применим к любому числу оставшихся координат.
-/

theorem singular_minor_flat
    {ι : Type*} [Fintype ι]
    (l : ι → ℝ) (a b c m : ℝ)
    (hb : ∀ j, b ≤ l j)
    (ha : ∀ j, l j ≤ a)
    (ht : ∑ j, l j = 1)
    (hm : m = 0)
    (hminor : (a-b)^2 ≤ 4*m*c) :
    ∀ j, l j = 1 / (Fintype.card ι : ℝ) := by
  have hab : a = b := by
    apply sub_eq_zero.mp
    apply vanish
    simpa only [hm, mul_zero, zero_mul] using hminor
  have hflat : ∀ j, l j = b := by
    intro j
    exact le_antisymm ((ha j).trans hab.le) (hb j)
  have hsum : (Fintype.card ι : ℝ) * b = 1 := by
    simpa only [hflat, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] using ht
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hsum
    exact zero_ne_one hsum
  intro j
  rw [hflat j, eq_div_iff hcard, mul_comm]
  exact hsum

def flat8 : S :=
  ⟨1/8, 1/8, 1/8, 1/8, 1/8,
   1/8, 1/8, 1/8, 0⟩

theorem singular_qutrit (s : S) (hs : H s)
    (ht : mass s = 1) (hi : s.i = 0) :
    s = flat8 := by
  have hq := hs.2.1 (1+s.g) (s.a-s.h) 0
  dsimp [quad, form] at hq
  rw [hi] at hq
  have he : s.a = s.h := by
    apply sub_eq_zero.mp
    apply vanish
    linear_combination hq
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,_,_⟩ := hs.1
  obtain ⟨eb,ec,ed,ee,ef,eg,eh⟩ :=
    plateau8 h1 h2 h3 h4 h5 h6 h7 he
  simp only [mass, eb, ec, ed, ee, ef, eg, eh, hi] at ht
  have ea : s.a = 1/8 := by
    linarith only [ht]
  apply S.ext
  · exact ea
  · exact eb.trans ea
  · exact ec.trans ea
  · exact ed.trans ea
  · exact ee.trans ea
  · exact ef.trans ea
  · exact eg.trans ea
  · exact eh.trans ea
  · exact hi

theorem flat8_feasible :
    H flat8 ∧ mass flat8 = 1 ∧ purity flat8 = 1/8 := by
  have hq : Pos3 (quad flat8) := by
    intro u v w
    calc
      0 ≤ (v^2+w^2)/8 := by positivity
      _ = quad flat8 u v w := by
        dsimp [quad, form, flat8]
        ring
  have hswap : swap67 flat8 = flat8 := rfl
  have hqs : Pos3 (quad (swap67 flat8)) := by
    rw [hswap]
    exact hq
  exact ⟨⟨by norm_num [Sorted, flat8], hq, hqs⟩,
    by norm_num [flat8, mass],
    by norm_num [flat8, purity]⟩

/-!
  Два полных критерия положительности квадратичных форм.
-/

private theorem pull_nonneg {a b : ℝ}
    (ha : 0 < a) (h : 0 ≤ a*b) : 0 ≤ b := by
  by_contra hn
  have hb : b < 0 := lt_of_not_ge hn
  exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg ha hb)

private theorem factor_test {t a b : ℝ}
    (c : ℝ) (hc : 0 < c)
    (he : t = c*(b-a)) :
    0 ≤ t ↔ a ≤ b := by
  rw [he]
  constructor
  · intro h
    exact sub_nonneg.mp (pull_nonneg hc h)
  · intro h
    exact mul_nonneg hc.le (sub_nonneg.mpr h)

theorem arrow_test (b c x y : ℝ)
    (hb : 0 < b) (hc : 0 < c) :
    Pos3 (form 1 b c x y 0) ↔
      0 ≤ 4*b*c - c*x^2 - b*y^2 := by
  constructor
  · intro h
    apply pull_nonneg (mul_pos hb hc)
    calc
      0 ≤ form 1 b c x y 0 (2*b*c) (x*c) (y*b) :=
        h _ _ _
      _ = b*c*(4*b*c-c*x^2-b*y^2) := by
        unfold form
        ring
  · intro h u v w
    apply pull_nonneg (show 0 < 4*b*c by positivity)
    calc
      0 ≤ c*(2*b*v-x*u)^2 +
          b*(2*c*w-y*u)^2 +
          (4*b*c-c*x^2-b*y^2)*u^2 :=
        add_nonneg
          (add_nonneg
            (mul_nonneg hc.le (sq_nonneg _))
            (mul_nonneg hb.le (sq_nonneg _)))
          (mul_nonneg h (sq_nonneg _))
      _ = 4*b*c * form 1 b c x y 0 u v w := by
        unfold form
        ring

theorem triangle_test (c x : ℝ)
    (hc : 0 < c) (hx : 0 ≤ x) :
    Pos3 (form 1 1 c x x x) ↔
      0 ≤ c*(2-x)-x^2 := by
  constructor
  · intro h
    apply pull_nonneg hc
    calc
      0 ≤ form 1 1 c x x x c c x := h _ _ _
      _ = c*(c*(2-x)-x^2) := by
        unfold form
        ring
  · intro h u v w
    apply pull_nonneg (show 0 < 4*c by positivity)
    have hfirst : 0 ≤ c*(2+x)*(u-v)^2 := by
      positivity
    calc
      0 ≤ c*(2+x)*(u-v)^2 +
          (2*c*w-x*(u+v))^2 +
          (c*(2-x)-x^2)*(u+v)^2 :=
        add_nonneg
          (add_nonneg hfirst (sq_nonneg _))
          (mul_nonneg h (sq_nonneg _))
      _ = 4*c * form 1 1 c x x x u v w := by
        unfold form
        ring

/-!
  Все восемь проекторных семейств.
-/

inductive Rank8 where
  | k1 | k2 | k3 | k4 | k5 | k6 | k7 | k8

def proj : Rank8 → ℝ → S
  | .k1, x => ⟨1+x,1,1,1,1,1,1,1,1⟩
  | .k2, x => ⟨1+x,1+x,1,1,1,1,1,1,1⟩
  | .k3, x => ⟨1+x,1+x,1+x,1,1,1,1,1,1⟩
  | .k4, x => ⟨1+x,1+x,1+x,1+x,1,1,1,1,1⟩
  | .k5, x => ⟨1+x,1+x,1+x,1+x,1+x,1,1,1,1⟩
  | .k6, x => ⟨1+x,1+x,1+x,1+x,1+x,1+x,1,1,1⟩
  | .k7, x => ⟨1+x,1+x,1+x,1+x,1+x,1+x,1+x,1,1⟩
  | .k8, x => ⟨1+x,1+x,1+x,1+x,1+x,1+x,1+x,1+x,1⟩

def rankValue : Rank8 → ℝ
  | .k1 => 1
  | .k2 => 2
  | .k3 => 3
  | .k4 => 4
  | .k5 => 5
  | .k6 => 6
  | .k7 => 7
  | .k8 => 8

def cubic (x : ℝ) : ℝ :=
  x^3 + 2*x^2 - 4*x - 4

def allowed : Rank8 → ℝ → Prop
  | .k1, x => x ≤ 2
  | .k2, x => x^2 ≤ 2
  | .k3, x => x ≤ 1
  | .k4, x => 2*x^2 ≤ 2+x
  | .k5, x => cubic x ≤ 0
  | .k6, x => x ≤ 2
  | .k7, x => x^2 ≤ 4+4*x
  | .k8, _ => True

theorem projector_mass (k : Rank8) (x : ℝ) :
    mass (proj k x) = 9 + rankValue k*x := by
  cases k <;> dsimp [proj, mass, rankValue] <;> ring

theorem projector_purity (k : Rank8) (x : ℝ) :
    purity (proj k x) =
      9 + 2*rankValue k*x + rankValue k*x^2 := by
  cases k <;> dsimp [proj, purity, rankValue] <;> ring

theorem normalized_projector_purity (k : Rank8) (x : ℝ) :
    purity (proj k x) / mass (proj k x)^2 =
      (9 + 2*rankValue k*x + rankValue k*x^2) /
        (9 + rankValue k*x)^2 := by
  rw [projector_mass, projector_purity]

private theorem projector_sorted
    (k : Rank8) (x : ℝ) (hx : 0 ≤ x) :
    Sorted (proj k x) := by
  have hbase : (1 : ℝ) ≤ 1+x :=
    le_add_of_nonneg_right hx
  cases k <;>
    simp only [proj, Sorted, le_refl, hbase,
      zero_le_one, true_and]

private theorem projector_p1
    (x : ℝ) (hx : 0 ≤ x) :
    Pos3 (form 1 1 1 x 0 0) ↔ x ≤ 2 := by
  rw [arrow_test 1 1 x 0 (by norm_num) (by norm_num)]
  refine factor_test (2+x) (by positivity) ?_
  ring

private theorem projector_p2 (x : ℝ) :
    Pos3 (form 1 1 1 x x 0) ↔ x^2 ≤ 2 := by
  rw [arrow_test 1 1 x x (by norm_num) (by norm_num)]
  refine factor_test 2 (by norm_num) ?_
  ring

private theorem projector_p3
    (x : ℝ) (hx : 0 ≤ x) :
    Pos3 (form 1 1 1 x x x) ↔ x ≤ 1 := by
  rw [triangle_test 1 x (by norm_num) hx]
  refine factor_test (2+x) (by positivity) ?_
  ring

private theorem projector_p4
    (x : ℝ) (hx : 0 ≤ x) :
    Pos3 (form 1 1 (1+x) x x x) ↔
      2*x^2 ≤ 2+x := by
  rw [triangle_test (1+x) x (by positivity) hx]
  refine factor_test 1 (by norm_num) ?_
  ring

private theorem projector_p5
    (x : ℝ) (hx : 0 ≤ x) :
    Pos3 (form 1 1 (1+x) x x 0) ↔
      cubic x ≤ 0 := by
  rw [arrow_test 1 (1+x) x x (by norm_num) (by positivity)]
  refine factor_test 1 (by norm_num) ?_
  unfold cubic
  ring

private theorem projector_p6a
    (x : ℝ) (hx : 0 ≤ x) :
    Pos3 (form 1 1 (1+x) x 0 0) ↔ x ≤ 2 := by
  rw [arrow_test 1 (1+x) x 0 (by norm_num) (by positivity)]
  refine factor_test ((1+x)*(2+x)) (by positivity) ?_
  ring

private theorem projector_p6b
    (x : ℝ) (hx : 0 ≤ x) :
    Pos3 (form 1 (1+x) (1+x) x x 0) ↔
      x^2 ≤ 2+2*x := by
  rw [arrow_test (1+x) (1+x) x x
    (by positivity) (by positivity)]
  refine factor_test (2*(1+x)) (by positivity) ?_
  ring

private theorem projector_p6
    (x : ℝ) (hx : 0 ≤ x) :
    (x ≤ 2 ∧ x^2 ≤ 2+2*x) ↔ x ≤ 2 := by
  constructor
  · intro h
    exact h.1
  · intro h
    refine ⟨h, ?_⟩
    calc
      x^2 = x*x := pow_two x
      _ ≤ 2*x := mul_le_mul_of_nonneg_right h hx
      _ ≤ 2+2*x := le_add_of_nonneg_left (by norm_num)

private theorem projector_p7
    (x : ℝ) (hx : 0 ≤ x) :
    Pos3 (form 1 (1+x) (1+x) x 0 0) ↔
      x^2 ≤ 4+4*x := by
  rw [arrow_test (1+x) (1+x) x 0
    (by positivity) (by positivity)]
  refine factor_test (1+x) (by positivity) ?_
  ring

private theorem projector_p8
    (x : ℝ) (hx : 0 ≤ x) :
    Pos3 (form 1 (1+x) (1+x) 0 0 0) := by
  intro u v w
  simp only [form, zero_mul, sub_zero, one_mul]
  positivity

private theorem duplicate_iff {P Q : Prop}
    (h : P ↔ Q) :
    (P ∧ P) ↔ Q := by
  constructor
  · intro hp
    exact h.mp hp.1
  · intro hq
    exact ⟨h.mpr hq, h.mpr hq⟩

theorem projector_threshold
    (k : Rank8) (x : ℝ) (hx : 0 ≤ x) :
    H (proj k x) ↔ allowed k x := by
  have hs := projector_sorted k x hx
  simp only [H, hs, true_and]
  cases k <;>
    simp only [proj, allowed, quad, swap67,
      add_sub_cancel_left, sub_self]
  · exact duplicate_iff (projector_p1 x hx)
  · exact duplicate_iff (projector_p2 x)
  · exact duplicate_iff (projector_p3 x hx)
  · exact duplicate_iff (projector_p4 x hx)
  · exact duplicate_iff (projector_p5 x hx)
  · exact
      (and_congr (projector_p6a x hx)
        (projector_p6b x hx)).trans (projector_p6 x hx)
  · exact duplicate_iff (projector_p7 x hx)
  · constructor
    · intro _
      trivial
    · intro _
      exact ⟨projector_p8 x hx, projector_p8 x hx⟩

theorem rank8_unbounded (x : ℝ) (hx : 0 ≤ x) :
    H (proj .k8 x) := by
  exact (projector_threshold .k8 x hx).2 trivial

/- Кубический порог пятого ранга. -/

theorem cubic_factor (x r : ℝ) :
    r*cubic x - x*cubic r =
      (x-r)*(r*x*(x+r+2)+4) := by
  unfold cubic
  ring

theorem cubic_positive_root :
    ∃! r : ℝ, 0 < r ∧ cubic r = 0 := by
  have hcont : Continuous cubic := by
    unfold cubic
    fun_prop
  have hinterval :
      (0 : ℝ) ∈ Set.Icc (cubic 1) (cubic 2) := by
    norm_num [Set.mem_Icc, cubic]
  obtain ⟨r,hr,he⟩ :=
    intermediate_value_Icc
      (show (1 : ℝ) ≤ 2 by norm_num)
      hcont.continuousOn hinterval
  have hrp : 0 < r :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hr.1
  refine ⟨r, ⟨hrp,he⟩, ?_⟩
  rintro x ⟨hx,hxe⟩
  have hp : 0 < r*x*(x+r+2)+4 := by positivity
  have hz : (x-r)*(r*x*(x+r+2)+4) = 0 := by
    simpa only [he, hxe, mul_zero, sub_zero] using
      (cubic_factor x r).symm
  exact sub_eq_zero.mp
    ((mul_eq_zero.mp hz).resolve_right hp.ne')

theorem cubic_cutoff (x r : ℝ)
    (hx : 0 ≤ x) (hr : 0 < r) (he : cubic r = 0) :
    cubic x ≤ 0 ↔ x ≤ r := by
  have hf : r*cubic x = (x-r)*(r*x*(x+r+2)+4) := by
    simpa only [he, mul_zero, sub_zero] using cubic_factor x r
  have hp : 0 < r*x*(x+r+2)+4 := by positivity
  constructor
  · intro h
    by_contra hn
    have hxr : r < x := lt_of_not_ge hn
    have h1 := mul_nonpos_of_nonneg_of_nonpos hr.le h
    rw [hf] at h1
    exact (not_lt_of_ge h1) (mul_pos (sub_pos.mpr hxr) hp)
  · intro h
    by_contra hn
    have hpos : 0 < cubic x := lt_of_not_ge hn
    have h1 := mul_pos hr hpos
    rw [hf] at h1
    have h2 := mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h) hp.le
    exact (not_lt_of_ge h2) h1

/-!
  Геометрия крайних лучей.
  Условие середины для ненулевой точки выпуклого конуса.
-/

def Extreme (s : S) : Prop :=
  H s ∧ 0 < mass s ∧
  ∀ y z : S, H y → H z →
    plus y z = scale 2 s →
    ∃ t : ℝ, 0 ≤ t ∧ y = scale t s

def faceLoss (s : S) (u v : ℝ) : ℝ :=
  (s.a-s.f) + (s.g-s.h) + quad s u v 0

theorem face_nonneg (s : S) (hs : H s) (u v : ℝ) :
    0 ≤ faceLoss s u v := by
  obtain ⟨h1,h2,h3,h4,h5,_,h7,_,_⟩ := hs.1
  have haf : s.f ≤ s.a :=
    h5.trans (h4.trans (h3.trans (h2.trans h1)))
  exact add_nonneg
    (add_nonneg (sub_nonneg.mpr haf) (sub_nonneg.mpr h7))
    (hs.2.1 u v 0)

/- Линейный член неотрицательной формы в нуле исчезает. -/

private theorem tangent_zero (a d : ℝ)
    (hp : ∀ t r : ℝ, 0 ≤ a*r^2 + d*t*r) :
    d = 0 := by
  apply vanish
  have hh := hp (a+1) (-d)
  linear_combination hh

private theorem binary_kernel
    (a b d u v : ℝ)
    (hp : ∀ x y : ℝ, 0 ≤ a*x^2+b*y^2-d*x*y)
    (hz : a*u^2+b*v^2-d*u*v = 0) :
    2*a*u = d*v ∧ 2*b*v = d*u := by
  constructor
  · apply sub_eq_zero.mp
    apply tangent_zero a
    intro t r
    have hh := hp (t*u+r) (t*v)
    linear_combination hh + t^2 * hz
  · apply sub_eq_zero.mp
    apply tangent_zero b
    intro t r
    have hh := hp (t*u) (t*v+r)
    linear_combination hh + t^2 * hz

theorem face_kernel (s : S) (hs : H s) (u v : ℝ)
    (he : faceLoss s u v = 0) :
    s.a = s.f ∧ s.h = s.g ∧
    2*s.i*u = (s.a-s.h)*v ∧
    2*s.g*v = (s.a-s.h)*u := by
  obtain ⟨h1,h2,h3,h4,h5,_,h7,_,_⟩ := hs.1
  have haf : s.f ≤ s.a :=
    h5.trans (h4.trans (h3.trans (h2.trans h1)))
  have hq := hs.2.1 u v 0
  unfold faceLoss at he
  have hzero : quad s u v 0 = 0 := by
    linarith only [he,haf,h7,hq]
  have hfa : s.a = s.f := by
    linarith only [he,haf,h7,hq]
  have hhg : s.h = s.g := by
    linarith only [he,haf,h7,hq]
  have hp : ∀ x y : ℝ,
      0 ≤ s.i*x^2+s.g*y^2-(s.a-s.h)*x*y := by
    intro x y
    simpa [quad, form] using hs.2.1 x y 0
  have hz :
      s.i*u^2+s.g*v^2-(s.a-s.h)*u*v = 0 := by
    simpa [quad, form] using hzero
  exact ⟨hfa,hhg,binary_kernel
    s.i s.g (s.a-s.h) u v hp hz⟩

def contactRay (u v : ℝ) : S :=
  ⟨u^2+2*u*v, u^2+2*u*v, u^2+2*u*v,
   u^2+2*u*v, u^2+2*u*v, u^2+2*u*v,
   u^2, u^2, v^2⟩

theorem contact_feasible (u v : ℝ)
    (hv : 0 < v) (hlo : v ≤ u) (hhi : u ≤ 2*v) :
    H (contactRay u v) := by
  have hu : 0 < u := lt_of_lt_of_le hv hlo
  refine ⟨?_, ?_, ?_⟩
  · dsimp [Sorted, contactRay]
    refine ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,
      ?_,le_rfl,?_,sq_nonneg _⟩
    · exact le_add_of_nonneg_right (by positivity)
    · have hm := mul_nonneg (sub_nonneg.mpr hlo)
        (show 0 ≤ u+v by positivity)
      linear_combination hm
  · intro x y z
    calc
      0 ≤ (v*x-u*y)^2 + (u^2+2*u*v)*z^2 := by
        positivity
      _ = quad (contactRay u v) x y z := by
        dsimp [quad, form, contactRay]
        ring
  · intro x y z
    have hp : 0 ≤ u*(2*v-u)*(y^2+z^2) :=
      mul_nonneg (mul_nonneg hu.le (sub_nonneg.mpr hhi))
        (by positivity)
    calc
      0 ≤ (v*x-u*y-u*z)^2 +
          u*(2*v-u)*(y^2+z^2) +
          u^2*(y-z)^2 :=
        add_nonneg
          (add_nonneg (sq_nonneg _) hp)
          (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = quad (swap67 (contactRay u v)) x y z := by
        dsimp [quad, form, swap67, contactRay]
        ring

theorem contact_extreme (u v : ℝ)
    (hv : 0 < v) (hlo : v ≤ u) (hhi : u ≤ 2*v) :
    Extreme (contactRay u v) := by
  have hu : 0 < u := lt_of_lt_of_le hv hlo
  refine ⟨contact_feasible u v hv hlo hhi, ?_, ?_⟩
  · dsimp [mass, contactRay]
    positivity
  · intro y z hy hz he
    have hsum :
        faceLoss y u v + faceLoss z u v = 0 := by
      calc
        _ = faceLoss (plus y z) u v := by
          dsimp [faceLoss, plus, quad, form]
          ring
        _ = 0 := by
          rw [he]
          dsimp [faceLoss, scale, contactRay, quad, form]
          ring
    have hfy : faceLoss y u v = 0 := by
      linarith only [hsum, face_nonneg y hy u v,
        face_nonneg z hz u v]
    obtain ⟨hf,hg,h1,h2⟩ := face_kernel y hy u v hfy
    rw [hg] at h1 h2
    obtain ⟨ha,hb,hc,hd,hee,_,hgg,hhh,hii⟩ := hy.1
    obtain ⟨eb,ec,ed,ee,ef,_,_⟩ :=
      plateau8 ha hb hc hd hee
        (le_refl y.f) (le_refl y.f) hf
    have hgy : 0 ≤ y.g :=
      hii.trans (hhh.trans hgg)
    have hne : u^2 ≠ 0 := by positivity
    have hA : y.a = y.g / u^2 * (u^2+2*u*v) := by
      rw [div_mul_eq_mul_div, eq_div_iff hne]
      linear_combination -u * h2
    have hG : y.g = y.g / u^2 * u^2 :=
      (div_mul_cancel₀ y.g hne).symm
    have hI : y.i = y.g / u^2 * v^2 := by
      rw [div_mul_eq_mul_div, eq_div_iff hne]
      linear_combination (u/2) * h1 - (v/2) * h2
    refine ⟨y.g/u^2, div_nonneg hgy (sq_nonneg u), ?_⟩
    apply S.ext
    · exact hA
    · exact eb.trans hA
    · exact ec.trans hA
    · exact ed.trans hA
    · exact ee.trans hA
    · exact ef.trans hA
    · exact hG
    · exact hg.trans hG
    · exact hI

theorem P6_single_contact :
    Extreme (contactRay 1 1) ∧
    detL (contactRay 1 1) = 0 ∧
    detL (swap67 (contactRay 1 1)) = 24 := by
  refine ⟨contact_extreme 1 1 (by norm_num)
    (by norm_num) (by norm_num), ?_⟩
  norm_num [detL, contactRay, swap67]

theorem nonprojector_single_contact :
    Extreme (contactRay 3 2) ∧
    detL (contactRay 3 2) = 0 ∧
    detL (swap67 (contactRay 3 2)) = 2016 ∧
    mass (contactRay 3 2) = 148 := by
  refine ⟨contact_extreme 3 2 (by norm_num)
    (by norm_num) (by norm_num), ?_⟩
  norm_num [detL, contactRay, swap67, mass]

/- Двойная сингулярность с двусторонней вариацией. -/

def drift (t : ℝ) : S :=
  ⟨18+t,15,9,9,9,9,9,6+t,5⟩

theorem drift_feasible (t : ℝ)
    (hl : -1 ≤ t) (hr : t ≤ 1) :
    H (drift t) := by
  have hq : Pos3 (quad (drift t)) := by
    intro u v w
    calc
      0 ≤ (3*v-2*u)^2 + (3*w-u)^2 :=
        add_nonneg (sq_nonneg _) (sq_nonneg _)
      _ = quad (drift t) u v w := by
        dsimp [quad, form, drift]
        ring
  have hswap : swap67 (drift t) = drift t := rfl
  refine ⟨?_, hq, ?_⟩
  · dsimp [Sorted, drift]
    refine ⟨?_,by norm_num,le_rfl,le_rfl,
      le_rfl,le_rfl,?_,?_,by norm_num⟩
    · linarith only [hl]
    · linarith only [hr]
    · linarith only [hl]
  · rw [hswap]
    exact hq

theorem double_singular_nonextreme :
    H (drift 0) ∧
    detL (drift 0) = 0 ∧
    detL (swap67 (drift 0)) = 0 ∧
    ¬ Extreme (drift 0) := by
  refine ⟨drift_feasible 0 (by norm_num) (by norm_num),
    by norm_num [detL, drift],
    by norm_num [detL, swap67, drift], ?_⟩
  rintro ⟨_,_,he⟩
  have hd : plus (drift 1) (drift (-1)) =
      scale 2 (drift 0) := by
    apply S.ext <;> norm_num [plus, scale, drift]
  obtain ⟨t,_,ht⟩ :=
    he (drift 1) (drift (-1))
      (drift_feasible 1 (by norm_num) (by norm_num))
      (drift_feasible (-1) (by norm_num) (by norm_num)) hd
  have ha := congrArg S.a ht
  have hb := congrArg S.b ht
  dsimp [drift, scale] at ha hb
  linarith only [ha,hb]

/- Двумерное слепое ядро пары линейных отображений. -/

def blind (p q : ℝ) : S :=
  ⟨p,0,q,0,q,0,0,p,0⟩

theorem blind_kernel (s : S) (p q u v w : ℝ) :
    quad (plus s (blind p q)) u v w = quad s u v w ∧
    quad (swap67 (plus s (blind p q))) u v w =
      quad (swap67 s) u v w ∧
    mass (blind p q) = 2*(p+q) := by
  dsimp [quad, form, plus, blind, swap67, mass]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/- Дополнительная алгебраическая ветвь Неона. -/

def neonF (a b y : ℝ) : ℝ :=
  4*y - y*(a-1)^2 - (b-y)^2

def neonG (a b y : ℝ) : ℝ :=
  4*y - (a-1)^2 - (b-1)^2

theorem neon_elimination (a b y : ℝ) :
    neonF a b y - y*neonG a b y =
      (y-1)*(b^2-5*y) := by
  unfold neonF neonG
  ring

theorem neon_branch (a b y : ℝ)
    (hy : 1 < y)
    (hf : neonF a b y = 0)
    (hg : neonG a b y = 0) :
    b^2 = 5*y ∧ (a-1)^2 = 2*b-y-1 := by
  have hz : (y-1)*(b^2-5*y) = 0 := by
    simpa only [hf, hg, mul_zero, sub_zero] using
      (neon_elimination a b y).symm
  have hb : b^2 = 5*y :=
    sub_eq_zero.mp
      ((mul_eq_zero.mp hz).resolve_left (sub_pos.mpr hy).ne')
  unfold neonG at hg
  refine ⟨hb, ?_⟩
  linear_combination -hg - hb

theorem neon_circle (a b : ℝ) :
    neonF a b 1 = 0 ∧ neonG a b 1 = 0 ↔
      (a-1)^2 + (b-1)^2 = 4 := by
  unfold neonF neonG
  constructor
  · rintro ⟨h,_⟩
    linear_combination -h
  · intro h
    constructor <;> linear_combination -h

/- Контрпример к достаточности двух верхних спектральных оценок. -/

def carbonExample : S :=
  ⟨1/6,1/6,1/6,1/6,1/6,1/6,0,0,0⟩

theorem carbon_counterexample :
    Sorted carbonExample ∧
    mass carbonExample = 1 ∧
    carbonExample.a ≤ 3/11 ∧
    carbonExample.a + carbonExample.b + carbonExample.c ≤ 1/2 ∧
    2503/17424 < purity carbonExample ∧
    ¬ H carbonExample := by
  refine ⟨by norm_num [Sorted, carbonExample],
    by norm_num [mass, carbonExample],
    by norm_num [carbonExample],
    by norm_num [carbonExample],
    by norm_num [purity, carbonExample], ?_⟩
  intro h
  have ha := (two_rows carbonExample h).1
  norm_num [rowA, carbonExample] at ha

/-!
  Алгебраическое ядро CCNR.
  r перечисляет девять сингулярных чисел realignment.
-/

theorem ccnr_bound (s r : S)
    (hs : H s) (ht : mass s = 1)
    (hf : purity r = purity s)
    (hmax : 1/3 ≤ r.a) :
    mass r ≤ 9/11 := by
  have hp : purity r ≤ 17/121 :=
    hf.trans_le (purity_bound s hs ht)
  have hsq : 0 ≤
      (r.a-1/3)^2 +
      (r.b-2/33)^2 +
      (r.c-2/33)^2 +
      (r.d-2/33)^2 +
      (r.e-2/33)^2 +
      (r.f-2/33)^2 +
      (r.g-2/33)^2 +
      (r.h-2/33)^2 +
      (r.i-2/33)^2 := by
    positivity
  unfold purity at hp
  unfold mass
  linear_combination
    (33/4) * hp + (33/4) * hsq + (9/2) * hmax

/-!
  Спектральный фильтр свидетеля.
  Порядок координат w произвольный.
-/

def witnessResidual (s w : S) (t : ℝ) : S :=
  ⟨32*w.a + 121*t*s.a - 17*t,
   32*w.b + 121*t*s.b - 17*t,
   32*w.c + 121*t*s.c - 17*t,
   32*w.d + 121*t*s.d - 17*t,
   32*w.e + 121*t*s.e - 17*t,
   32*w.f + 121*t*s.f - 17*t,
   32*w.g + 121*t*s.g - 17*t,
   32*w.h + 121*t*s.h - 17*t,
   32*w.i + 121*t*s.i - 17*t⟩

theorem residual_identity (s w : S) (t : ℝ) :
    purity (witnessResidual s w t) =
      1024*purity w + 14641*t^2*purity s +
      7744*t*pairing s w -
      1088*t*mass w - 4114*t^2*mass s +
      2601*t^2 := by
  dsimp [witnessResidual, purity, pairing, mass]
  ring

theorem witness_filter (s w : S) (t : ℝ)
    (hs : H s) (ht : mass s = 1)
    (hw : mass w = t) (htp : 0 < t)
    (hneg : pairing s w < 0) :
    17*t^2 < 32*purity w := by
  have hp := homogeneous_purity s hs
  rw [ht] at hp
  have hm := mul_le_mul_of_nonneg_left hp (sq_nonneg t)
  have hn := mul_neg_of_pos_of_neg htp hneg
  have hr : 0 ≤ purity (witnessResidual s w t) := by
    unfold purity
    positivity
  rw [residual_identity, hw, ht] at hr
  linear_combination
    (1/32) * hr + (121/32) * hm + 242 * hn

theorem normalized_witness_filter (s w : S)
    (hs : H s) (ht : mass s = 1)
    (hw : mass w = 1)
    (hneg : pairing s w < 0) :
    17/32 < purity w := by
  have h := witness_filter s w 1 hs ht hw (by norm_num) hneg
  linarith only [h]

/- Спектральные оценки трёх вершин семейства Чоя. -/

theorem choi_vertices (s : S)
    (hs : H s) (ht : mass s = 1) :
    2/15 ≤ 3*(s.h+s.i) ∧
    2/15 ≤ -2*s.a+s.e+s.f+2*(s.g+s.h+s.i) := by
  have hA := (two_rows s hs).1
  have hB := hs.2.1 2 1 0
  have hC := hs.2.1 1 1 1
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,_⟩ := hs.1
  dsimp [rowA] at hA
  dsimp [quad, form] at hB hC
  dsimp [mass] at ht
  have ha : s.a ≤ 3*(s.h+s.i) := by
    linear_combination
      hB + h1 + h2 + h3 + h4 + h5 + h6 + h8
  have htop : s.a+s.b+s.c ≤ 1/2 := by
    linear_combination (1/2) * hC + (1/2) * ht
  have hd : s.d ≤ 1/6 := by
    linear_combination
      (1/3) * htop + (1/3) * h1 +
      (2/3) * h2 + h3
  have hef : 2/15 ≤ s.e+s.f := by
    linear_combination
      (2/5) * htop + (2/5) * hd - (2/5) * ht +
      (3/5) * h5 + (6/5) * h6 +
      (4/5) * h7 + (2/5) * h8
  have htail : 1 ≤ 22*(s.h+s.i) := by
    linear_combination
      7 * ha + 6 * h1 + 5 * h2 + 4 * h3 +
      3 * h4 + 2 * h5 + h6 - ht
  constructor
  · linarith only [htail]
  · linear_combination 2 * hA + hef

theorem choi_affine_lower
    (a b c A B C : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : a+b+c = 2)
    (hA : 2/15 ≤ A) (hB : 2/15 ≤ B) (hC : 2/15 ≤ C) :
    2/15 ≤ (a*A+b*B+c*C)/2 := by
  have h1 := mul_le_mul_of_nonneg_left hA ha
  have h2 := mul_le_mul_of_nonneg_left hB hb
  have h3 := mul_le_mul_of_nonneg_left hC hc
  linear_combination
    (1/2) * h1 + (1/2) * h2 + (1/2) * h3 -
    (1/15) * ht

theorem choi_weight_counterexample :
    (1+(0 : ℝ))*(1/21+1/21) < 1/8 := by
  norm_num

theorem choi_order_counterexample :
    (1 : ℝ)+3+0 ≥ 2 ∧ 3 > (1 : ℝ)+1 ∧ ¬ (1 : ℝ) < 1 := by
  norm_num

theorem choi_normalized_order (a b c : ℝ)
    (hc : 0 ≤ c) (ht : a+b+c = 2)
    (hb : a+1 < b) :
    a < 1/2 := by
  linarith only [hc,ht,hb]

/-!
  Четырёхфазовые продуктовые тождества.
  Каждый левый член является элементом внешнего произведения.
-/

open scoped ComplexConjugate

def ketEntry {ι : Type*} (v : ι → ℂ) (i j : ι) : ℂ :=
  v i * conj (v j)

def phaseProduct {α β : Type*}
    (a b : α → ℂ) (c d : β → ℂ)
    (z t : ℂ) (p : α × β) : ℂ :=
  (a p.1 + z*b p.1) * (c p.2 - t*d p.2)

def phaseSum {α β : Type*}
    (a b : α → ℂ) (c d : β → ℂ)
    (t : ℂ) (p q : α × β) : ℂ :=
  ketEntry (phaseProduct a b c d 1 1) p q +
  ketEntry (phaseProduct a b c d (-1) (-1)) p q +
  ketEntry (phaseProduct a b c d Complex.I t) p q +
  ketEntry (phaseProduct a b c d (-Complex.I) (-t)) p q

/- Параллелограмм для элементов внешнего произведения. -/

private theorem ket_pair {ι : Type*}
    (f g : ι → ℂ) (p q : ι) :
    ketEntry (fun r => f r + g r) p q +
    ketEntry (fun r => f r - g r) p q =
      2 * (ketEntry f p q + ketEntry g p q) := by
  simp only [ketEntry, map_add, map_sub]
  ring

/- Попарное сокращение нечётных по фазе слагаемых. -/

private theorem phase_pair {α β : Type*}
    (a b : α → ℂ) (c d : β → ℂ)
    (z t : ℂ) (p q : α × β) :
    ketEntry (phaseProduct a b c d z t) p q +
    ketEntry (phaseProduct a b c d (-z) (-t)) p q =
      2 * (
        ketEntry (fun r : α × β =>
          a r.1*c r.2-z*t*(b r.1*d r.2)) p q +
        ketEntry (fun r : α × β =>
          z*(b r.1*c r.2)-t*(a r.1*d r.2)) p q) := by
  let f : α × β → ℂ := fun r =>
    a r.1*c r.2-z*t*(b r.1*d r.2)
  let g : α × β → ℂ := fun r =>
    z*(b r.1*c r.2)-t*(a r.1*d r.2)
  have hp :
      phaseProduct a b c d z t = fun r => f r + g r := by
    funext r
    dsimp [phaseProduct, f, g]
    ring
  have hm :
      phaseProduct a b c d (-z) (-t) =
        fun r => f r - g r := by
    funext r
    dsimp [phaseProduct, f, g]
    ring
  rw [hp, hm]
  exact ket_pair f g p q

private theorem imaginary_square :
    Complex.I * Complex.I = -1 := by
  simpa only [pow_two] using Complex.I_sq

private theorem imaginary_pair (x y : ℂ) :
    (Complex.I*x) * conj (Complex.I*y) = x * conj y := by
  rw [map_mul, Complex.conj_I]
  calc
    _ = -(Complex.I*Complex.I) * (x*conj y) := by ring
    _ = x * conj y := by
      rw [imaginary_square, neg_neg, one_mul]

private theorem phase_same_aux
    (A B C D E F G J : ℂ) :
    2 * ((A-D)*conj (E-J) + (B-C)*conj (F-G)) +
    2 * ((A+D)*conj (E+J) +
      (Complex.I*B-Complex.I*C) *
        conj (Complex.I*F-Complex.I*G)) =
    4 * (A*conj E + (B-C)*conj (F-G) + D*conj J) := by
  rw [← mul_sub Complex.I B C,
      ← mul_sub Complex.I F G,
      imaginary_pair (B-C) (F-G)]
  simp only [map_add, map_sub]
  ring

private theorem phase_opposite_aux
    (A B C D E F G J : ℂ) :
    2 * ((A-D)*conj (E-J) + (B-C)*conj (F-G)) +
    2 * ((A-D)*conj (E-J) +
      (Complex.I*B+Complex.I*C) *
        conj (Complex.I*F+Complex.I*G)) =
    4 * ((A-D)*conj (E-J) + B*conj F + C*conj G) := by
  rw [← mul_add Complex.I B C,
      ← mul_add Complex.I F G,
      imaginary_pair (B+C) (F+G)]
  simp only [map_add, map_sub]
  ring

theorem four_phase_identities {α β : Type*}
    (a b : α → ℂ) (c d : β → ℂ)
    (p q : α × β) :
    phaseSum a b c d Complex.I p q =
      4 * (
        ketEntry (fun r : α × β => a r.1*c r.2) p q +
        ketEntry (fun r : α × β =>
          b r.1*c r.2-a r.1*d r.2) p q +
        ketEntry (fun r : α × β => b r.1*d r.2) p q) ∧
    phaseSum a b c d (-Complex.I) p q =
      4 * (
        ketEntry (fun r : α × β =>
          a r.1*c r.2-b r.1*d r.2) p q +
        ketEntry (fun r : α × β => b r.1*c r.2) p q +
        ketEntry (fun r : α × β => a r.1*d r.2) p q) := by
  constructor
  · unfold phaseSum
    rw [add_assoc,
      phase_pair a b c d 1 1 p q,
      phase_pair a b c d Complex.I Complex.I p q]
    simp only [ketEntry, one_mul, imaginary_square,
      neg_one_mul, sub_neg_eq_add]
    exact phase_same_aux
      (a p.1*c p.2) (b p.1*c p.2)
      (a p.1*d p.2) (b p.1*d p.2)
      (a q.1*c q.2) (b q.1*c q.2)
      (a q.1*d q.2) (b q.1*d q.2)
  · unfold phaseSum
    rw [add_assoc,
      phase_pair a b c d 1 1 p q,
      phase_pair a b c d Complex.I (-Complex.I) p q]
    simp only [ketEntry, one_mul, mul_neg, neg_mul,
      imaginary_square, neg_neg, sub_neg_eq_add]
    exact phase_opposite_aux
      (a p.1*c p.2) (b p.1*c p.2)
      (a p.1*d p.2) (b p.1*d p.2)
      (a q.1*c q.2) (b q.1*c q.2)
      (a q.1*d q.2) (b q.1*d q.2)

/- Диагональный блок разложения I - |ψ⟩⟨ψ|. -/

theorem schmidt_diagonal (a b c u v w : ℝ)
    (hn : a^2+b^2+c^2 = 1) :
    u^2+v^2+w^2 - (a*u+b*v+c*w)^2 =
      (b*u-a*v)^2 + (c*u-a*w)^2 + (c*v-b*w)^2 := by
  linear_combination -(u^2+v^2+w^2) * hn

theorem schmidt_remainders (a b c : ℝ)
    (hn : a^2+b^2+c^2 = 1) :
    1/2 ≤ 1-a*b ∧
    1/2 ≤ 1-a*c ∧
    1/2 ≤ 1-b*c ∧
    0 ≤ 1-2*a*b ∧
    0 ≤ 1-2*a*c ∧
    0 ≤ 1-2*b*c := by
  have hab : 2*a*b ≤ 1 := by
    linear_combination hn + sq_nonneg (a-b) + sq_nonneg c
  have hac : 2*a*c ≤ 1 := by
    linear_combination hn + sq_nonneg (a-c) + sq_nonneg b
  have hbc : 2*b*c ≤ 1 := by
    linear_combination hn + sq_nonneg (b-c) + sq_nonneg a
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linarith only [hab]
  · linarith only [hac]
  · linarith only [hbc]
  · exact sub_nonneg.mpr hab
  · exact sub_nonneg.mpr hac
  · exact sub_nonneg.mpr hbc

/-!
  Пересечение отрезка между P1 и P8 с шаром чистоты.
-/

def bridgeSegment (t : ℝ) : S :=
  plus (scale (1-t) peak) (scale t flat8)

theorem segment_identity (t : ℝ) :
    purity (bridgeSegment t) - 1/8 =
      (1-t)*(15-37*t)/968 := by
  dsimp [purity, bridgeSegment, plus, scale, peak, flat8]
  ring

theorem segment_above_ball (t : ℝ)
    (ht : t < 15/37) :
    1/8 < purity (bridgeSegment t) := by
  apply sub_pos.mp
  rw [segment_identity]
  have h1 : 0 < 1-t := by
    linarith only [ht]
  have h2 : 0 < 15-37*t := by
    linarith only [ht]
  positivity

/-!
  Внешняя матричная граница.

  D  — исходный IsDensityMatrix.
  AP — исходный IsAbsolutelyPPT.
  AS — исходный IsAbsolutelySeparable.
  sp — упорядоченный спектр.

  Поля MatrixFacts задают матричные результаты,
  необходимые при подключении FormalConjectures.
-/

abbrev QutritMatrix :=
  Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ

structure MatrixFacts
    (D AP AS : QutritMatrix → Prop)
    (sp : QutritMatrix → S) : Prop where
  traceOne :
    ∀ ρ, D ρ → mass (sp ρ) = 1
  hildebrand :
    ∀ ρ, D ρ → (AP ρ ↔ H (sp ρ))
  purityBall :
    ∀ ρ, D ρ → purity (sp ρ) ≤ 1/8 → AS ρ
  peakSeparable :
    ∀ ρ, D ρ → sp ρ = peak → AS ρ

def InteriorFrontier
    (D AS : QutritMatrix → Prop)
    (sp : QutritMatrix → S) : Prop :=
  ∀ ρ, D ρ →
    H (sp ρ) →
    0 < (sp ρ).i →
    1/8 < purity (sp ρ) →
    purity (sp ρ) < 17/121 →
    AS ρ

theorem matrix_purity_bound
    {D AP AS : QutritMatrix → Prop}
    {sp : QutritMatrix → S}
    (F : MatrixFacts D AP AS sp)
    (ρ : QutritMatrix) (hd : D ρ) (hp : AP ρ) :
    purity (sp ρ) ≤ 17/121 := by
  exact purity_bound (sp ρ)
    ((F.hildebrand ρ hd).mp hp)
    (F.traceOne ρ hd)

theorem matrix_singular_boundary
    {D AP AS : QutritMatrix → Prop}
    {sp : QutritMatrix → S}
    (F : MatrixFacts D AP AS sp)
    (ρ : QutritMatrix) (hd : D ρ) (hp : AP ρ)
    (hz : (sp ρ).i = 0) :
    sp ρ = flat8 ∧ AS ρ := by
  have hh := (F.hildebrand ρ hd).mp hp
  have he := singular_qutrit (sp ρ) hh (F.traceOne ρ hd) hz
  refine ⟨he, F.purityBall ρ hd ?_⟩
  rw [he]
  exact flat8_feasible.2.2.le

theorem reduce_to_interior
    {D AP AS : QutritMatrix → Prop}
    {sp : QutritMatrix → S}
    (F : MatrixFacts D AP AS sp) :
    (∀ ρ, D ρ → AP ρ → AS ρ) ↔
      InteriorFrontier D AS sp := by
  constructor
  · intro hall ρ hd hh _ _ _
    exact hall ρ hd ((F.hildebrand ρ hd).mpr hh)
  · intro hinterior ρ hd hp
    have hh := (F.hildebrand ρ hd).mp hp
    have ht := F.traceOne ρ hd
    have hbound := purity_bound (sp ρ) hh ht
    obtain ⟨_,_,_,_,_,_,_,_,hi⟩ := hh.1
    rcases lt_or_eq_of_le hi with hi' | hi'
    · rcases le_or_gt (purity (sp ρ)) (1/8) with hb | hb
      · exact F.purityBall ρ hd hb
      · rcases lt_or_eq_of_le hbound with hl | he
        · exact hinterior ρ hd hh hi' hb hl
        · exact F.peakSeparable ρ hd
            ((unique_peak (sp ρ) hh ht).mp he)
    · exact (matrix_singular_boundary F ρ hd hp hi'.symm).2

end Oqp15TwoQutritAppt.Core
end
