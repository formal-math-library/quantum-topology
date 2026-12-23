import Canon.Topology.Knot.Polynomial.Existence.ReadOff
import Canon.Topology.Knot.Polynomial.Existence.Exists
import Canon.Topology.Knot.Polynomial.Existence.PlanarCode
import Canon.Topology.Knot.Polynomial.Existence.Isotopy
import Canon.Topology.Knot.Polynomial.Existence.CurlTangency
import Canon.Topology.Knot.Polynomial.Existence.Skein
import Canon.Topology.Knot.Polynomial.Existence.Triangle

open LaurentPolynomial

namespace Khovanov.Code.OCode
open LinkCode

/-- The writhe of an oriented code, that is, the total of the signs of its crossings. -/
def wr (E : OCode) : ℤ := ∑ p, (E.sign p : ℤ)

/-- Codes related by an oriented isomorphism have the same writhe. -/
theorem wr_oiso {E F : OCode} (φ : OIso E.o F.o) : F.wr = E.wr := by
  unfold wr
  refine Eq.symm (Fintype.sum_equiv φ.e _ _ fun p => ?_)
  change (E.sign p : ℤ) = F.sign (φ.e p)
  rw [sign, sign, φ.sign_eq]

variable (E : OCode)

/-- Legs 0 and 1 of a crossing determine the orientation on all four of its legs. -/
theorem crossF_out (p : E.M.C) : ∃ a b, ∀ i, E.o.out (p, i) = crossF a b i := by
  have leg₂ : E.o.out (p, 2) = !E.o.out (p, 0) := E.o.opp p 0
  have leg₃ : E.o.out (p, 3) = !E.o.out (p, 1) := E.o.opp p 1
  refine Exists.intro (E.o.out (p, 0)) ⟨E.o.out (p, 1), fun i => ?_⟩
  fin_cases i
  exacts [rfl, rfl, leg₂.trans rfl, leg₃.trans rfl]

/-- Switching a crossing negates its own sign. -/
theorem sign_switch_self (p : E.M.C) : (E.switch p).sign p = -E.sign p := by
  obtain ⟨a, b, hab⟩ := crossF_out E p
  simp only [turn, Orientation.switch, LinkCode.sign, switch, sign, hab, ↓reduceIte]
  clear hab
  revert a b
  decide

/-- Switching a crossing has no effect on the sign of any other crossing. -/
theorem sign_switch_ne {p q : E.M.C} (hqp : q ≠ p) : (E.switch p).sign q = E.sign q := by
  simp only [turn, Orientation.switch, LinkCode.sign, switch, sign, hqp, ↓reduceIte]
  rfl

/-- Switching a crossing lowers the writhe by twice the sign of that crossing. -/
theorem wr_switch (p : E.M.C) : (E.switch p).wr = E.wr - 2 * E.sign p := by
  have pointwise : ∀ q : E.M.C, ((E.switch p).sign q : ℤ) =
      E.sign q - if q = p then 2 * (E.sign p : ℤ) else 0 := by
    intro q
    by_cases hq : q = p
    · rw [hq, sign_switch_self, if_pos rfl, Units.val_neg]
      ring
    · rw [sign_switch_ne E hq, if_neg hq, sub_zero]
  have summed : ∑ q, ((E.switch p).sign q : ℤ) = ∑ q : E.M.C,
      ((E.sign q : ℤ) - if q = p then 2 * (E.sign p : ℤ) else 0) :=
    Finset.sum_congr rfl fun q _ => pointwise q
  unfold wr
  rw [summed, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp

/-- Summing over the crossings that survive a splice amounts to summing over all crossings and
subtracting the removed ones. -/
theorem sum_splice (N : LinkCode) (D : Finset N.C) (glue : N.C × ZMod 4 → N.C × ZMod 4)
    (wt : N.C → ℤ) :
    ∑ p : (N.splice D glue).C, wt p.1 = (∑ p, wt p) - ∑ p ∈ D, wt p := by
  have survivors :
      ∑ p : (N.splice D glue).C, wt p.1 = ∑ p ∈ Finset.univ.filter (· ∉ D), wt p :=
    (Finset.sum_subtype _ (by simp) wt).symm
  refine survivors.trans (eq_sub_of_add_eq ?_)
  rw [← Finset.sdiff_eq_filter, Finset.sum_sdiff (Finset.subset_univ D)]

/-- Erasing a set of crossings removes their signs from the writhe. -/
theorem wr_erase (D : Finset E.M.C) :
    (E.erase D).wr = E.wr - ∑ p ∈ D, (E.sign p : ℤ) :=
  sum_splice E.M D _ fun p => (E.sign p : ℤ)

/-- Smoothing a crossing along the orientation removes its sign from the writhe. -/
theorem wr_smooth (p : E.M.C) : (E.smooth p).wr = E.wr - E.sign p := by
  have remaining := sum_splice E.M {p}
    (fun i => (i.1, smoothConn (decide (E.M.sign E.o p = -1)) i.2))
    fun q => (E.sign q : ℤ)
  rw [Finset.sum_singleton] at remaining
  exact remaining

/-- The writhe does not change under the move `r3`. -/
theorem wr_r3 (τ : E.M.Triangle) : (⟨r3 τ, E.o.r3 τ⟩ : OCode).wr = E.wr := rfl

/-- The signs at the two corners of a bigon are opposite. -/
theorem sign_bigon {p q : E.M.C} {i j : ZMod 4} (hi : E.M.α (p, i) = (q, j))
    (hi' : E.M.α (p, i + 1) = (q, j - 1)) (hij : (i - j).val % 2 = 0) :
    E.sign q = -E.sign p := by
  obtain ⟨a, b, hp⟩ := crossF_out E p
  obtain ⟨c, d, hq⟩ := crossF_out E q
  have arc := E.o.edge (p, i)
  have arc' := E.o.edge (p, i + 1)
  rw [hi] at arc
  rw [hi'] at arc'
  simp only [LinkCode.sign, sign, hp, hq] at arc arc' ⊢
  clear hi hi' hp hq
  revert a b c d i j
  decide

end Khovanov.Code.OCode

namespace Khovanov.Code.Params

open OCode LinkCode

variable {A : Type*} [CommRing A] (Q : Params A)

/-- What `Params.exists_value` guarantees of a value on oriented codes: invariance under
isomorphism, the skein relation, the rules for curls, bigons and triangles, and the value `1`
on crossingless codes with one circle or none. -/
def IsVal (ν : OCode → A) : Prop :=
  (∀ E F : OCode, E.M.Planar → F.M.Planar → Nonempty (OIso E.o F.o) → ν E = ν F) ∧
  (∀ E : OCode, E.M.Planar → ∀ p,
    ν E = ν (E.switch p) + (E.sign p : ℤ) * Q.z * ν (E.smooth p)) ∧
  (∀ (E : OCode) (p : E.M.C) (i : ZMod 4), E.M.Planar → (E.erase {p}).M.Planar →
    E.M.α (p, i) = (p, i + 1) →
      ν E = ((Q.a ^ (E.sign p : ℤ) : Aˣ) : A) * ν (E.erase {p})) ∧
  (∀ (E : OCode) (p q : E.M.C) (i j : ZMod 4), E.M.Planar → (E.erase {p, q}).M.Planar →
    p ≠ q → E.M.α (p, i) = (q, j) → E.M.α (p, i + 1) = (q, j - 1) →
      (i - j).val % 2 = 0 → ν E = ν (E.erase {p, q})) ∧
  (∀ (E : OCode) (τ : E.M.Triangle), τ.Layered → E.M.Planar → (LinkCode.r3 τ).Planar →
    ν E = ν ⟨LinkCode.r3 τ, E.o.r3 τ⟩) ∧
  (∀ E : OCode, IsEmpty E.M.C → E.M.free = 1 → ν E = 1) ∧
  (∀ E : OCode, IsEmpty E.M.C → E.M.free = 0 → ν E = 1)

/-- The value `v` multiplied by the writhe-th power of the unit `u`. -/
def wval (ν : OCode → A) (g : Aˣ) (E : OCode) : A := ((g ^ E.wr : Aˣ) : A) * ν E

variable {Q}
variable {ν : OCode → A} (hν : Q.IsVal ν) (g : Aˣ)

include hν

/-- The normalised value agrees on planar codes that are isomorphic as oriented codes. -/
theorem wval_oiso {E F : OCode} (hE : E.M.Planar) (hF : F.M.Planar) (φ : OIso E.o F.o) :
    wval ν g E = wval ν g F := by
  have same := hν.1 E F hE hF ⟨φ⟩
  rw [wval, wval, same, wr_oiso φ]

/-- If `u a = 1`, a curl can be erased without changing the normalised value. -/
theorem wval_curl (hg : g * Q.a = 1) (E : OCode) (p : E.M.C) (i : ZMod 4)
    (hE : E.M.Planar) (hD : (E.erase {p}).M.Planar) (hp : E.M.α (p, i) = (p, i + 1)) :
    wval ν g E = wval ν g (E.erase {p}) := by
  have split : E.wr = (E.erase {p}).wr + E.sign p := by
    rw [wr_erase, Finset.sum_singleton]
    ring
  have cancel : g ^ E.wr * Q.a ^ (E.sign p : ℤ) = g ^ (E.erase {p}).wr := by
    rw [split, zpow_add, mul_assoc, ← mul_zpow, hg, one_zpow, mul_one]
  have curl := hν.2.2.1 E p i hE hD hp
  rw [wval, wval, curl, ← mul_assoc, ← Units.val_mul, cancel]

/-- A bigon can be erased without changing the normalised value. -/
theorem wval_bigon (E : OCode) (p q : E.M.C) (i j : ZMod 4) (hE : E.M.Planar)
    (hD : (E.erase {p, q}).M.Planar) (hpq : p ≠ q) (hi : E.M.α (p, i) = (q, j))
    (hi' : E.M.α (p, i + 1) = (q, j - 1)) (hij : (i - j).val % 2 = 0) :
    wval ν g E = wval ν g (E.erase {p, q}) := by
  have level : (E.erase {p, q}).wr = E.wr := by
    rw [wr_erase, Finset.sum_pair hpq, sign_bigon E hi hi' hij, Units.val_neg]
    ring
  have bigon := hν.2.2.2.1 E p q i j hE hD hpq hi hi' hij
  rw [wval, wval, bigon, level]

/-- The normalised value is unchanged by the move `r3` at a layered triangle. -/
theorem wval_r3 (E : OCode) (τ : E.M.Triangle) (hτ : τ.Layered) (hE : E.M.Planar)
    (hτE : (LinkCode.r3 τ).Planar) :
    wval ν g E = wval ν g ⟨LinkCode.r3 τ, E.o.r3 τ⟩ := by
  have slide := hν.2.2.2.2.1 E τ hτ hE hτE
  rw [wval, wval, slide, wr_r3]

/-- At a positive crossing the normalised value satisfies a skein relation with coefficients
`u ^ 2` and `u z`. -/
theorem wval_skein (E : OCode) (hE : E.M.Planar) (p : E.M.C) (pos : E.sign p = 1) :
    wval ν g E =
      (g : A) ^ 2 * wval ν g (E.switch p) + g * Q.z * wval ν g (E.smooth p) := by
  have switched : g ^ E.wr = g ^ 2 * g ^ (E.switch p).wr := by
    rw [wr_switch, pos, ← zpow_natCast, ← zpow_add]
    congr 1
    push_cast
    ring
  have smoothed : g ^ E.wr = g * g ^ (E.smooth p).wr := by
    rw [wr_smooth, pos, ← zpow_one_add]
    congr 1
    push_cast
    ring
  have switchedA := congrArg Units.val switched
  have smoothedA := congrArg Units.val smoothed
  simp only [Units.val_mul, Units.val_pow_eq_pow_val] at switchedA smoothedA
  have skein := hν.2.1 E hE p
  rw [wval, wval, wval, skein, pos]
  push_cast
  linear_combination (ν (E.switch p)) * switchedA + (Q.z * ν (E.smooth p)) * smoothedA

end Khovanov.Code.Params

namespace Khovanov.PlaneDiagram

open Code LinkCode OCode Params

/-- The code of a plane diagram together with the orientation it inherits. -/
noncomputable def ocode (G : PlaneDiagram) : OCode := ⟨code G, orient G⟩

/-- Plane diagrams have planar oriented codes. -/
theorem planar_ocode (G : PlaneDiagram) : (ocode G).M.Planar := planar_code G

section Value

variable {A : Type*} [CommRing A] {Q : Params A} {ν : OCode → A}
variable (hν : Q.IsVal ν) (g : Aˣ)

include hν

/-- The normalised value of a diagram can be computed on any oriented code isomorphic to the
code of the diagram. -/
theorem wval_of_oiso {G : PlaneDiagram} (F : OCode) (φ : OIso (orient G) F.o) :
    wval ν g (ocode G) = wval ν g F :=
  wval_oiso hν g (planar_ocode G) (φ.toIso.planar (planar_code G)) φ

/-- Planar isotopic diagrams have the same normalised value. -/
theorem wval_isotopic {G H : PlaneDiagram} (iso : G.Isotopic H) :
    wval ν g (ocode G) = wval ν g (ocode H) := by
  obtain ⟨φ⟩ := code_isotopic iso
  exact wval_of_oiso hν g (ocode H) φ

/-- A curl move leaves the normalised value alone, provided `u a = 1`. -/
theorem wval_curlMove (hg : g * Q.a = 1) {σ : SignType} {B : Set (ℝ × ℝ)}
    {G H : PlaneDiagram} (mv : G.IsCurlMove σ B H) :
    wval ν g (ocode G) = wval ν g (ocode H) := by
  obtain ⟨p, i, hp, -, ⟨φ⟩⟩ := code_curl mv
  refine (wval_of_oiso hν g ((ocode H).erase {p}) φ).trans (Eq.symm ?_)
  exact wval_curl hν g hg (ocode H) p i (planar_ocode H)
    (φ.toIso.planar (planar_ocode G)) hp

/-- A tangency move leaves the normalised value alone. -/
theorem wval_tangencyMove {B : Set (ℝ × ℝ)} {G H : PlaneDiagram}
    (mv : G.IsTangencyMove B H) : wval ν g (ocode G) = wval ν g (ocode H) := by
  obtain ⟨p, q, i, j, hpq, hi, hi', hij, ⟨φ⟩⟩ := code_tangency mv
  have even : (i - j).val % 2 = 0 := by
    obtain ⟨n, hn⟩ := hij
    rw [hn]
    clear hn hi hi'
    revert n
    decide
  refine (wval_of_oiso hν g ((ocode H).erase {p, q}) φ).trans (Eq.symm ?_)
  exact wval_bigon hν g (ocode H) p q i j (planar_ocode H)
    (φ.toIso.planar (planar_ocode G)) hpq hi hi' even

/-- A triangle move leaves the normalised value alone. -/
theorem wval_triangleMove {B : Set (ℝ × ℝ)} {G H : PlaneDiagram}
    (mv : G.IsTriangleMove B H) : wval ν g (ocode G) = wval ν g (ocode H) := by
  rcases code_triangle mv with unmoved | ⟨τ, hτ, ⟨φ⟩⟩
  · exact unmoved.elim fun φ => wval_of_oiso hν g (ocode H) φ
  · refine Eq.trans ?_ (wval_of_oiso hν g ⟨r3 τ, (orient G).r3 τ⟩ φ).symm
    exact wval_r3 hν g (ocode G) τ hτ (planar_ocode G)
      (φ.toIso.planar (planar_ocode H))

/-- When `u a = 1`, every Reidemeister move preserves the normalised value. -/
theorem wval_reidemeister (hg : g * Q.a = 1) {G H : PlaneDiagram}
    (mv : G.ReidemeisterMove H) : wval ν g (ocode G) = wval ν g (ocode H) := by
  obtain ⟨B, step | step | step | step | step | step | step⟩ := mv
  · exact wval_curlMove hν g hg step
  · exact (wval_curlMove hν g hg step).symm
  · exact wval_curlMove hν g hg step
  · exact (wval_curlMove hν g hg step).symm
  · exact wval_tangencyMove hν g step
  · exact (wval_tangencyMove hν g step).symm
  · exact wval_triangleMove hν g step

/-- The normalised values of a skein triple of diagrams satisfy the skein relation. -/
theorem wval_skeinTriple {B : Set (ℝ × ℝ)} {pt : ℝ × ℝ} {X Y Z : PlaneDiagram}
    (triple : IsSkeinTriple B pt X Y Z) :
    wval ν g (ocode X) =
      (g : A) ^ 2 * wval ν g (ocode Y) + g * Q.z * wval ν g (ocode Z) := by
  obtain ⟨p, -, pos, ⟨φ⟩, ⟨ψ⟩⟩ := code_skein triple
  rw [wval_of_oiso hν g ((ocode X).switch p) φ, wval_of_oiso hν g ((ocode X).smooth p) ψ]
  exact wval_skein hν g (ocode X) (planar_ocode X) p pos

/-- The normalised value is `1` on a diagram whose code has no crossings and no more than one
free circle. -/
theorem wval_empty_code {G : PlaneDiagram} (bare : IsEmpty (code G).C)
    (few : (code G).free ≤ 1) : wval ν g (ocode G) = 1 := by
  have flat : (ocode G).wr = 0 := by
    have : IsEmpty (ocode G).M.C := bare
    simp [OCode.wr]
  rw [wval, flat, zpow_zero, Units.val_one, one_mul]
  obtain none | one := Nat.le_one_iff_eq_zero_or_eq_one.1 few
  · exact hν.2.2.2.2.2.2 (ocode G) bare none
  · exact hν.2.2.2.2.2.1 (ocode G) bare one

end Value

end Khovanov.PlaneDiagram
