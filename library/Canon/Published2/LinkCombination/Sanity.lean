/-
Tests for framed links coloured by linear combinations of objects.
-/
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Links2.LinkCombination.Semion
import Canon.Lemmas.QuantumInvariant.HopfValue
import Canon.Lemmas.TensorCat.VecG.TrivialTwist
import Canon.Published2.LinkCombination
import Canon.ReshetikhinTuraev.ColourSum
import Canon.ReshetikhinTuraev.Refined

/-!
# Tests for links coloured by linear combinations

* Every framed link has values that depend on the linear combinations multilinearly, and for single
  objects as colours they are the invariants of the coloured link.  Without a ribbon structure there
  is no value.
* With the dimensions as coefficients the values are the colour sums, and with the refined Kirby
  colours the graded evaluations.
* In the semion category a framed link with linking matrix `A`, whose `i`-th component is coloured
  by `c i 0` times the unit and `c i 1` times the semion, has exactly the value
  `∑_x (∏_i c i (x i)) * i ^ (xᵀ A x)`.  So a knot with framing `a` has `c 0 0 + c 0 1 * i ^ a`,
  and on the Hopf link each component has its own colour.
* The parts of the Kirby colour add up to it, and so do the values of a link that is coloured by
  these parts.
-/

namespace Published2.LinkCombination.Sanity

universe w v u

open CategoryTheory MonoidalCategory Limits TensorCat ReshetikhinTuraev groupCohomology
open scoped Manifold

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {m : ℕ} (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)

section Family

variable {J : Type*} [Fintype J] (V : J → C) [HasBiproduct V]

/-- Without a ribbon structure there is no value. -/
theorem not_isValue (hθ : ¬ IsRibbon θ) (c : Fin m → J → k) (F : k) : ¬ IsValue k θ V L c F :=
  fun h => hθ h.1

/-- **The values are multilinear in the colours.** -/
theorem exists_multilinearMap (hθ : IsRibbon θ) :
    ∃ F : MultilinearMap k (fun _ : Fin m => J → k) k, ∀ c, IsValue k θ V L c (F c) := by
  obtain ⟨n, w, e, h⟩ := L.exists_isFramedClosure
  refine ⟨∑ col : Component w → J, endScalar k (braidClosureValue.colouredTrace θ V w col) •
    (MultilinearMap.mkPiAlgebra k (Fin m) k).compLinearMap fun i => LinearMap.proj (col (e i)),
    fun c => ⟨hθ, n, w, e, h, ?_⟩⟩
  rw [sum_apply]
  exact Finset.sum_congr rfl fun col _ => mul_comm _ _

/-- **With single objects as colours** the value is the invariant of the coloured link. -/
theorem isValue_single_iff [DecidableEq J] (f : Fin m → J) (F : k) :
    IsValue k θ V L (fun i => Pi.single (f i) 1) F ↔ IsRibbon θ ∧
      ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (e : Fin m → Component w)
        (col : Component w → J), Braid.IsFramedClosure w L e ∧ (∀ i, col (e i) = f i) ∧
          F = endScalar k (braidClosureValue.colouredTrace θ V w col) := by
  have key : ∀ {n : ℕ} {w : List (Fin (n - 1) × Bool)} {e : Fin m → Component w}
      {col : Component w → J}, Braid.IsFramedClosure w L e → (∀ i, col (e i) = f i) →
      ∑ col' : Component w → J, (∏ i, (Pi.single (f i) 1 : J → k) (col' (e i))) *
          endScalar k (braidClosureValue.colouredTrace θ V w col') =
        endScalar k (braidClosureValue.colouredTrace θ V w col) := by
    intro n w e col h hcol
    rw [Finset.sum_eq_single col (fun col' _ hne => ?_) fun h' => absurd (Finset.mem_univ _) h',
      Finset.prod_eq_one fun i _ => by rw [hcol, Pi.single_eq_same], one_mul]
    obtain ⟨c, hc⟩ := Function.ne_iff.1 hne
    obtain ⟨i, rfl⟩ := h.bijective.2 c
    rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
    exact Pi.single_eq_of_ne (hcol i ▸ hc) 1
  refine and_congr_right fun _ => exists_congr fun n => exists_congr fun w => exists_congr fun e =>
    ⟨fun ⟨h, hF⟩ => ?_, fun ⟨col, h, hcol, hF⟩ => ⟨h, hF.trans (key h hcol).symm⟩⟩
  have hcol : ∀ i, f ((Equiv.ofBijective e h.bijective).symm (e i)) = f i := fun i =>
    congrArg f ((Equiv.ofBijective e h.bijective).symm_apply_apply i)
  exact ⟨fun c => f ((Equiv.ofBijective e h.bijective).symm c), h, hcol, hF.trans (key h hcol)⟩

/-- With the dimensions as coefficients the value is the colour sum. -/
theorem isValue_dim_iff (F : k) :
    IsValue k θ V L (fun _ j => ribbonScalarDim k θ (V j)) F ↔ IsColourSum k θ V L F := by
  refine and_congr_right fun _ => exists_congr fun n => exists_congr fun w => exists_congr fun e =>
    and_congr_right fun h => ?_
  refine Eq.congr_right (Finset.sum_congr rfl fun col _ => ?_)
  rw [← (Equiv.ofBijective e h.bijective).prod_comp]
  rfl

end Family

section Degrees

variable {G : Type*} (deg : SimpleClass C → G)

/-- A simple object has its dimension as coefficient in the part of its own degree. -/
theorem refinedKirbyColour_mk (X : C) [Simple X] :
    refinedKirbyColour k θ deg (deg (SimpleClass.mk X)) (SimpleClass.mk X) =
      ribbonScalarDim k θ X :=
  (if_pos rfl).trans (ribbonScalarDim_eq_of_iso k θ (SimpleClass.nonempty_out_mk_iso X).some)

/-- It does not occur in the parts of the other degrees. -/
theorem refinedKirbyColour_of_ne {g : G} {a : SimpleClass C} (h : deg a ≠ g) :
    refinedKirbyColour k θ deg g a = 0 :=
  if_neg h

/-- The parts of all degrees add up to the Kirby colour. -/
theorem sum_refinedKirbyColour [Fintype G] (a : SimpleClass C) :
    ∑ g, refinedKirbyColour k θ deg g a = ribbonScalarDim k θ a.out := by
  classical
  rw [Finset.sum_eq_single (deg a) (fun g _ hg => refinedKirbyColour_of_ne deg hg.symm)
    fun h => absurd (Finset.mem_univ _) h]
  exact if_pos rfl

/-- With the refined Kirby colours the value is the graded evaluation. -/
theorem isValue_refinedKirbyColour_iff [Fintype (SimpleClass C)]
    [HasBiproduct fun a : SimpleClass C => a.out] (d : Fin m → G) (F : k) :
    IsValue k θ (fun a : SimpleClass C => a.out) L (fun i => refinedKirbyColour k θ deg (d i)) F ↔
      IsRibbon θ ∧ IsGradedEvaluation k θ deg L d F := by
  have key : ∀ {n : ℕ} {w : List (Fin (n - 1) × Bool)} {e : Fin m → Component w}
      {d' : Component w → G} (_ : Fintype (SimpleClass C)), Braid.IsFramedClosure w L e →
      (∀ i, d' (e i) = d i) →
      ∑ col : Component w → SimpleClass C, (∏ i, refinedKirbyColour k θ deg (d i) (col (e i))) *
          endScalar k (braidClosureValue.colouredTrace θ (fun a : SimpleClass C => a.out) w col) =
        braidClosureValue.gradedKirbySum k θ (fun a : SimpleClass C => a.out) deg w d' := by
    intro n w e d' _ h hd
    refine Finset.sum_congr rfl fun col _ => ?_
    split_ifs with hcol
    · rw [← (Equiv.ofBijective e h.bijective).prod_comp]
      congr 1
      exact Finset.prod_congr rfl fun i _ => if_pos ((hcol (e i)).trans (hd i))
    · obtain ⟨c, hc⟩ := not_forall.1 hcol
      obtain ⟨i, rfl⟩ := h.bijective.2 c
      rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
      exact if_neg fun h' => hc (h'.trans (hd i).symm)
  constructor
  · rintro ⟨hθ, n, w, e, h, hF⟩
    have hd : ∀ i, d ((Equiv.ofBijective e h.bijective).symm (e i)) = d i := fun i =>
      congrArg d ((Equiv.ofBijective e h.bijective).symm_apply_apply i)
    exact ⟨hθ, n, w, e, fun c => d ((Equiv.ofBijective e h.bijective).symm c), h, hd, inferInstance,
      inferInstance, hF.trans (key _ h hd)⟩
  · rintro ⟨hθ, n, w, e, d', h, hd, inst, _, hF⟩
    refine ⟨hθ, n, w, e, h, hF.trans ?_⟩
    rw [← key inst h hd]
    congr!

/-- **The refined values add up to the unrefined one.** -/
theorem exists_sum_isValue [Fintype G] [Fintype (SimpleClass C)]
    [HasBiproduct fun a : SimpleClass C => a.out] (hθ : IsRibbon θ) :
    ∃ z : (Fin m → G) → k, (∀ d, IsValue k θ (fun a : SimpleClass C => a.out) L
        (fun i => refinedKirbyColour k θ deg (d i)) (z d)) ∧
      IsColourSum k θ (fun a : SimpleClass C => a.out) L (∑ d, z d) := by
  classical
  obtain ⟨F, hF⟩ := exists_multilinearMap (k := k) L (fun a : SimpleClass C => a.out) hθ
  have h := hF fun _ => ∑ g, refinedKirbyColour k θ deg g
  rw [F.map_sum] at h
  refine ⟨fun d => F fun i => refinedKirbyColour k θ deg (d i), fun d => hF _,
    (isValue_dim_iff L (fun a : SimpleClass C => a.out) _).1 ?_⟩
  convert h using 2
  funext a
  rw [Finset.sum_apply, sum_refinedKirbyColour]

end Degrees

end General

/-- In super vector spaces with the trivial twist the odd line has the dimension `-1`, so it has the
coefficient `-1` in the part of its degree. -/
theorem refinedKirbyColour_fermion :
    refinedKirbyColour ℂ (Iso.refl (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.fermion))))
        (VecG.simpleClassEquiv ℂ (mulAbelianCocycles₃.toCocycle VecG.fermion)).symm VecG.genTwo
        (VecG.simpleClassEquiv ℂ (mulAbelianCocycles₃.toCocycle VecG.fermion) VecG.genTwo) =
      -1 := by
  refine (if_pos (Equiv.symm_apply_apply _ _)).trans ?_
  rw [VecG.ribbonScalarDim_refl_out, VecG.fermion_braid, if_pos ⟨rfl, rfl⟩]
  simp

section Semion

variable {m : ℕ} (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)

/-- **Links coloured by combinations of the unit and the semion** have exactly one value. -/
theorem isValue_semion_iff (c : Fin m → ZMod 2 → ℂ) (F : ℂ) :
    IsValue ℂ (VecG.twist VecG.semion) semionLine L c F ↔
      F = ∑ x : Fin m → ZMod 2, (∏ i, c i (x i)) * Complex.I ^
        ∑ i, ∑ j, ((x i).val : ℤ) * L.toLink.linkingMatrix L.framing i j * (x j).val := by
  constructor
  · rintro ⟨-, n, w, e, h, rfl⟩
    exact sum_colouredTrace_semion h fun x t => (∏ i, c i (x i)) * t
  · rintro rfl
    obtain ⟨n, w, e, h⟩ := L.exists_isFramedClosure
    exact ⟨VecG.isRibbon_twist _, n, w, e, h,
      (sum_colouredTrace_semion h fun x t => (∏ i, c i (x i)) * t).symm⟩

/-- A knot with framing `a` coloured by `c 0 0` times the unit and `c 0 1` times the semion has the
value `c 0 0 + c 0 1 * i ^ a`. -/
theorem isValue_semion_knot_iff
    (K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (c : Fin 1 → ZMod 2 → ℂ) (F : ℂ) :
    IsValue ℂ (VecG.twist VecG.semion) semionLine K c F ↔
      F = c 0 0 + c 0 1 * Complex.I ^ K.framing 0 := by
  rw [isValue_semion_iff, ← (Equiv.funUnique (Fin 1) (ZMod 2)).symm.sum_comp,
    show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
  have h1 : ((1 : ZMod 2).val : ℤ) = 1 := rfl
  simp [Knot.Link.linkingMatrix, h1, -ZMod.natCast_val]

/-- **On the Hopf link each component has its own colour**: with framings `a` and `b` and the
combinations `c 0`, `c 1` of the unit and the semion, the pairs of colours have the values `1`,
`i ^ a`, `i ^ b` and `-(i ^ (a + b))`. -/
theorem isValue_semion_hopf_iff (a b : ℤ) (c : Fin 2 → ZMod 2 → ℂ) (F : ℂ) :
    IsValue ℂ (VecG.twist VecG.semion) semionLine
        (⟨(Braid.ClosedBraid.closedBraid _ id Braid.existsUnique_sameCycle_sq).toSphere, ![a, b]⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) c F ↔
      F = c 0 0 * c 1 0 + c 0 1 * c 1 0 * Complex.I ^ a + c 0 0 * c 1 1 * Complex.I ^ b -
        c 0 1 * c 1 1 * Complex.I ^ (a + b) := by
  have hA : ∀ i j : Fin 2, (Braid.ClosedBraid.closedBraid _ id
      Braid.existsUnique_sameCycle_sq).toSphere.linkingMatrix ![a, b] i j =
        if i = j then ![a, b] i else 1 := fun i j => by
    change (if i = j then _ else _) = _
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hij]
    · rw [if_neg hij, if_neg hij]
      have := (Braid.isFramedClosure_sq Braid.existsUnique_sameCycle_sq).linkingMatrix_apply i j
      rw [Braid.linkingMatrix_sq, if_neg hij] at this
      simpa [Knot.Link.linkingMatrix, hij] using this
  have h1 : ((1 : ZMod 2).val : ℤ) = 1 := rfl
  have hI : Complex.I ^ (a + 1 + (1 + b)) = -Complex.I ^ (a + b) := by
    rw [show a + 1 + (1 + b) = a + b + 2 by ring, zpow_add₀ Complex.I_ne_zero]
    simp
  rw [isValue_semion_iff, ← (finTwoArrowEquiv (ZMod 2)).symm.sum_comp, Fintype.sum_prod_type,
    show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide),
    Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  simp [finTwoArrowEquiv, hA, h1, -ZMod.natCast_val, hI]
  refine Eq.congr_right ?_
  ring

end Semion

end Published2.LinkCombination.Sanity
