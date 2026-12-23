import Canon.Topology.VectorBundle.Constructions
import Mathlib.Algebra.Group.EvenFunction
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Analysis.Quaternion
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Topology.ContinuousMap.Basic

open WithLp
open scoped Quaternion LinearAlgebra.Projectivization

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)
local notation "𝕊" n:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 : ℝ)
noncomputable section

/-- The *octonions* (Cayley numbers) `𝕆 = ℍ ⊕ ℍ`, the Cayley–Dickson double of the quaternions,
as the real inner product space `WithLp 2 (ℍ × ℍ)`: its norm is `‖(a, b)‖ = √(N(a)² + N(b)²)`, which
is the octonion norm `N(p) = √(p p̄)`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.14.1.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §60.1, Definition before Lemma 60.3;
Ranicki, Algebraic and Geometric Surgery, Example 5.7; Baez, The Octonions, arXiv:math/0105155.
Catalogue: ht-con-octonion. -/
def Octonion : Type := WithLp 2 (ℍ[ℝ] × ℍ[ℝ])

namespace Octonion

/-- The octonion norm `N(a, b) = √(N(a)² + N(b)²)`, the `L²` norm of `ℍ ⊕ ℍ`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.14.1.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §60.1, Definition before Lemma 60.3;
Ranicki, Algebraic and Geometric Surgery, Example 5.7; Baez, The Octonions, arXiv:math/0105155.
Catalogue: ht-con-octonion. -/
instance : NormedAddCommGroup Octonion :=
  inferInstanceAs (NormedAddCommGroup (WithLp 2 (ℍ[ℝ] × ℍ[ℝ])))

/-- `𝕆 = ℝ⁸` as a real inner product space (the orthogonal sum of two copies of `ℍ = ℝ⁴`).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.14.1.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §60.1, Definition before Lemma 60.3;
Ranicki, Algebraic and Geometric Surgery, Example 5.7; Baez, The Octonions, arXiv:math/0105155.
Catalogue: ht-con-octonion. -/
instance : InnerProductSpace ℝ Octonion :=
  inferInstanceAs (InnerProductSpace ℝ (WithLp 2 (ℍ[ℝ] × ℍ[ℝ])))

/-- The octonion `(a, b) ∈ ℍ ⊕ ℍ`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.14.1.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §60.1, Definition before Lemma 60.3;
Ranicki, Algebraic and Geometric Surgery, Example 5.7; Baez, The Octonions, arXiv:math/0105155.
Catalogue: ht-con-octonion. -/
def mk (a b : ℍ[ℝ]) : Octonion := toLp 2 (a, b)

/-- The first quaternion component `a` of `(a, b)`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.14.1.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §60.1, Definition before Lemma 60.3;
Ranicki, Algebraic and Geometric Surgery, Example 5.7; Baez, The Octonions, arXiv:math/0105155.
Catalogue: ht-con-octonion. -/
def fst (p : Octonion) : ℍ[ℝ] := (ofLp (p : WithLp 2 (ℍ[ℝ] × ℍ[ℝ]))).1

/-- The second quaternion component `b` of `(a, b)`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.14.1.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §60.1, Definition before Lemma 60.3;
Ranicki, Algebraic and Geometric Surgery, Example 5.7; Baez, The Octonions, arXiv:math/0105155.
Catalogue: ht-con-octonion. -/
def snd (p : Octonion) : ℍ[ℝ] := (ofLp (p : WithLp 2 (ℍ[ℝ] × ℍ[ℝ]))).2

/-- Octonion conjugation `(a, b)‾ = (ā, -b)`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.14.1.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §60.1, Definition before Lemma 60.3;
Ranicki, Algebraic and Geometric Surgery, Example 5.7; Baez, The Octonions, arXiv:math/0105155.
Catalogue: ht-con-octonion. -/
instance : Star Octonion := ⟨fun p => mk (star p.fst) (-p.snd)⟩

/-- The Cayley–Dickson product `(a, b)(c, d) = (ac - d̄b, da + bc̄)`, neither commutative nor
associative; its unit is `(1, 0)`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.14.1.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §60.1, Definition before Lemma 60.3;
Ranicki, Algebraic and Geometric Surgery, Example 5.7; Baez, The Octonions, arXiv:math/0105155.
Catalogue: ht-con-octonion. -/
instance : Mul Octonion :=
  ⟨fun p q => mk (p.fst * q.fst - star q.snd * p.snd) (q.snd * p.fst + p.snd * star q.fst)⟩

/-- The unit `1 = (1, 0)` of the octonions.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.14.1.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §60.1, Definition before Lemma 60.3;
Ranicki, Algebraic and Geometric Surgery, Example 5.7; Baez, The Octonions, arXiv:math/0105155.
Catalogue: ht-con-octonion. -/
instance : One Octonion := ⟨mk 1 0⟩

end Octonion

namespace DivisionAlgebra

variable (V : Type*) [NormedAddCommGroup V]

/-- `E_K = {(x, y) ∈ K ⊕ K | N(x)² + N(y)² = 1}` for a normed (division) algebra `K` with norm `N`,
a subspace of `K ⊕ K = WithLp 2 (K × K)`; only the norm of `K` enters.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.14.1.
See more: Baez, The Octonions, arXiv:math/0105155, §3 (Hopf bundles).
Catalogue: ht-con-the-spaces-e-k-and-g-k-for-a-normed-division-algebra-k. -/
def pairSphere : Set (WithLp 2 (V × V)) := {p | ‖(ofLp p).1‖ ^ 2 + ‖(ofLp p).2‖ ^ 2 = 1}

/-- `G_K = {x ∈ K | N(x) = 1}`, the unit sphere of the normed (division) algebra `K`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.14.1.
See more: Baez, The Octonions, arXiv:math/0105155, §3 (Hopf bundles).
Catalogue: ht-con-the-spaces-e-k-and-g-k-for-a-normed-division-algebra-k. -/
abbrev unitSphere : Set V := Metric.sphere 0 1

variable {V} [Mul V]

/-- The action `g • (x, y) = (gx, gy)` of `g ∈ G_K` (`N(g) = 1`) on `E_K`; it lands in `E_K`
because `N(gx)² + N(gy)² = N(x)² + N(y)²` when `N(g) = 1`, given `N(xy) = N(x) N(y)`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.14.1.
See more: Baez, The Octonions, arXiv:math/0105155, §3 (Hopf bundles).
Catalogue: ht-con-action-of-g-k-on-e-k-and-the-octonionic-equivalence-relation. -/
def pairSmul (hm : ∀ x y : V, ‖x * y‖ = ‖x‖ * ‖y‖) (g : V) (hg : ‖g‖ = 1) (p : pairSphere V) :
    pairSphere V :=
  ⟨toLp 2 (g * (ofLp p.1).1, g * (ofLp p.1).2), by
    simpa only [pairSphere, Set.mem_ofPred_eq, hm, hg, one_mul] using p.2⟩

/-- The relation `(x, y) ∼ (gx, gy)` for `g ∈ G_K` on `E_K`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.14.1.
See more: Baez, The Octonions, arXiv:math/0105155, §3 (Hopf bundles).
Catalogue: ht-con-action-of-g-k-on-e-k-and-the-octonionic-equivalence-relation. -/
def PairRel (p q : pairSphere V) : Prop :=
  ∃ g ∈ unitSphere V, ofLp (q : WithLp 2 (V × V)) = (g * (ofLp p.1).1, g * (ofLp p.1).2)

/-- The Hopf relation on `E_K`: `(x, y) ∼ (x', y')` iff `N(x) = N(x')` and `x̄y = x̄'y'`, that is
`[x : y] = [x' : y']` in `KP¹`. For associative `K` (`ℝ, ℂ, ℍ`) it is the orbit relation of the
`G_K`-action `(x, y) ∼ (gx, gy)`. For `K = 𝕆` it is not Davis–Kirk's literal relation: it
replaces the usual clause `(x, y) ∼ (gx, gy)`, and its classes are the fibres `{(u, um)}` of
the Hopf map `S¹⁵ → S⁸`. It does not relate `(x, y)` to `(gx, gy)` in general (a nonzero
associator moves `x̄y`), and the relation generated by `(x, y) ∼ (gx, gy)` is strictly coarser.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.14.1.
See more: Baez, The Octonions, arXiv:math/0105155, §3 (Hopf bundles).
Catalogue: ht-con-action-of-g-k-on-e-k-and-the-octonionic-equivalence-relation. -/
def pairSetoid [Star V] : Setoid (pairSphere V) where
  r p q := ‖(ofLp p.1).1‖ = ‖(ofLp q.1).1‖ ∧
    star (ofLp p.1).1 * (ofLp p.1).2 = star (ofLp q.1).1 * (ofLp q.1).2
  iseqv := ⟨fun _ => ⟨rfl, rfl⟩, fun h => ⟨h.1.symm, h.2.symm⟩,
    fun h₁ h₂ => ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩⟩

end DivisionAlgebra

/-- *Real projective space* `RPⁿ`: the space of lines through the origin in `ℝⁿ⁺¹` (Mathlib's
`ℙ ℝ ℝⁿ⁺¹`), topologised as the quotient of `ℝⁿ⁺¹ ∖ 0` by `v ∼ λv` (the instance below, that of
`ℙ ℝ ℝⁿ⁺¹`), equivalently as the quotient of `Sⁿ` by `x ∼ -x`; for `n = 0` a point.
See more: Friedl, Algebraic Topology I–VI, §3.9; Gallier, Notes on Convex Sets, Polytopes, Polyhedra,
arXiv:0805.0292; Møller, From singular chains to Alexander Duality, 1.77.
Original citation: Hatcher, Vector Bundles and K-Theory.
See more: Friedl, Algebraic topology I - VI, §3.9.
Original citation: Milnor, Stasheff, Characteristic Classes, Example 4.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Gallier, Notes on Convex Sets, Polytopes, Polyhedra,
arXiv:0805.0292.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.14.2.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §3.9 (and §3.7); Bauer, Characteristic
classes in topology, geometry, and algebra.
Catalogue: ht-def-real-projective-space. -/
def FinRealProjectiveSpace (n : ℕ) : Type := ℙ ℝ (𝔼 (n + 1))

namespace FinRealProjectiveSpace

/-- The canonical (double covering) map `p : Sⁿ → RPⁿ`, `x ↦ ℝx`.
See more: Friedl, Algebraic Topology I–VI, §3.9; Gallier, Notes on Convex Sets, Polytopes, Polyhedra,
arXiv:0805.0292; Møller, From singular chains to Alexander Duality, 1.77.
Original citation: Hatcher, Vector Bundles and K-Theory.
See more: Friedl, Algebraic topology I - VI, §3.9.
Original citation: Milnor, Stasheff, Characteristic Classes, Example 4.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Gallier, Notes on Convex Sets, Polytopes, Polyhedra,
arXiv:0805.0292.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.14.2.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §3.9 (and §3.7); Bauer, Characteristic
classes in topology, geometry, and algebra.
Catalogue: ht-def-real-projective-space. -/
def proj (n : ℕ) (x : 𝕊 n) : FinRealProjectiveSpace n :=
  Projectivization.mk ℝ (x : 𝔼 (n + 1)) (ne_zero_of_mem_unit_sphere x)

/-- The topology of `RPⁿ`: that of `ℙ ℝ ℝⁿ⁺¹` (`Projectivization.quotientTopologicalSpace`), the
quotient topology of `ℝⁿ⁺¹ ∖ 0` under `v ↦ ℝv`; `proj : Sⁿ → RPⁿ` is a quotient map.
See more: Friedl, Algebraic Topology I–VI, §3.9; Gallier, Notes on Convex Sets, Polytopes, Polyhedra,
arXiv:0805.0292; Møller, From singular chains to Alexander Duality, 1.77.
Original citation: Hatcher, Vector Bundles and K-Theory.
See more: Friedl, Algebraic topology I - VI, §3.9.
Original citation: Milnor, Stasheff, Characteristic Classes, Example 4.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Gallier, Notes on Convex Sets, Polytopes, Polyhedra,
arXiv:0805.0292.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.14.2.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §3.9 (and §3.7); Bauer, Characteristic
classes in topology, geometry, and algebra.
Catalogue: ht-def-real-projective-space. -/
instance (n : ℕ) : TopologicalSpace (FinRealProjectiveSpace n) :=
  inferInstanceAs (TopologicalSpace (ℙ ℝ (𝔼 (n + 1))))

variable {m n : ℕ}

/-- The map `f : RPᵐ → RPⁿ`, `[v] ↦ [g(v/‖v‖)]`, induced by an antipodal map `g : Sᵐ → Sⁿ`
(`g (-x) = -g x`, Mathlib's `Function.Odd`): the unique map with `f ∘ p_m = p_n ∘ g`.
See more: May, A Concise Course in Algebraic Topology, §4, unnumbered, prose (p. 141).
Catalogue: ht-def-antipodal-map. -/
def map (g : C(𝕊 m, 𝕊 n)) (hg : Function.Odd g) :
    C(FinRealProjectiveSpace m, FinRealProjectiveSpace n) where
  toFun := Projectivization.lift
    (fun v => proj n (g ⟨‖(v : 𝔼 (m + 1))‖⁻¹ • (v : 𝔼 (m + 1)), mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 v.2)])⟩)) (by
    have mem : ∀ w : 𝔼 (m + 1), w ≠ 0 → ‖w‖⁻¹ • w ∈ 𝕊 m := fun w hw => mem_sphere_zero_iff_norm.2
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)])
    have key : ∀ (s : ℝ) (w : 𝔼 (m + 1)), 0 < s → ‖s • w‖⁻¹ • (s • w) = ‖w‖⁻¹ • w := by
      intro s w hs
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, smul_smul, mul_inv_rev, mul_assoc,
        inv_mul_cancel₀ hs.ne', mul_one]
    rintro ⟨a, ha⟩ ⟨b, hb⟩ t (hab : a = t • b)
    show proj n (g ⟨‖a‖⁻¹ • a, mem a ha⟩) = proj n (g ⟨‖b‖⁻¹ • b, mem b hb⟩)
    have ht : t ≠ 0 := by rintro rfl; exact ha (by rw [hab, zero_smul])
    rcases ht.lt_or_gt with ht | ht
    · have e : (⟨‖a‖⁻¹ • a, mem a ha⟩ : 𝕊 m) = -⟨‖b‖⁻¹ • b, mem b hb⟩ := by
        apply Subtype.ext
        show ‖a‖⁻¹ • a = -(‖b‖⁻¹ • b)
        rw [hab, ← neg_smul_neg t b, key _ _ (neg_pos.2 ht), norm_neg, smul_neg]
      rw [e, hg]
      exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨-1, by rw [coe_neg_sphere, neg_one_smul]⟩
    · have e : (⟨‖a‖⁻¹ • a, mem a ha⟩ : 𝕊 m) = ⟨‖b‖⁻¹ • b, mem b hb⟩ := by
        apply Subtype.ext
        show ‖a‖⁻¹ • a = ‖b‖⁻¹ • b
        rw [hab]
        exact key t b ht
      rw [e])
  continuous_toFun := by
    have hp : Continuous (proj n) :=
      continuous_quotient_mk'.comp (continuous_subtype_val.subtype_mk _)
    have hN : Continuous fun v : { v : 𝔼 (m + 1) // v ≠ 0 } => ‖(v : 𝔼 (m + 1))‖⁻¹ • v.1 :=
      (continuous_subtype_val.norm.inv₀ fun v => norm_ne_zero_iff.2 v.2).smul
        continuous_subtype_val
    exact (hp.comp (g.continuous.comp (hN.subtype_mk _))).quotient_lift _

end FinRealProjectiveSpace

end
