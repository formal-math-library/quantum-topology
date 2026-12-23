import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereBase
import Canon.Other.Proofs.Lemmas.StableHomotopy.JoinHomotopy
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The base of the universal family of spheres with a chosen line

For a coordinate `a` let `H'` be the elements of the group of the family that fix `a`. A point of
the base `(EK × frames) / H` with a vector not orthogonal to the frame lifts continuously to
`(EK × frames) / H'`, the direction of the vector in the frame becoming the `a`th vector. An
element commuting with `H'` that reverses the `a`th coordinate alone translates `(EK × frames) / H'`
homotopically to the suspension: one more coordinate has room to turn the `a`th vector.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval
open Topology Set Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ}

namespace Frame

/-- The frame in one more coordinate, its `a`th vector turned towards the new coordinate by the
angle `π t`. -/
def turn (a : ι) (t : I) (f : Frame ι q) : Frame ι (q + 1) :=
  ⟨fun i => if i = a then Real.cos (π * t) • f.raise.1 a +
      Real.sin (π * t) • Sum.elim (0 : ι → ℝ) (Fin.cons 1 0)
    else f.raise.1 i, fun i j => by
    have h0 : ∀ l, ∑ k, f.raise.1 l k * Sum.elim (0 : ι → ℝ) (Fin.cons (1 : ℝ) 0) k = 0 :=
      fun l => by simp [Fintype.sum_sum_type, Fin.sum_univ_succ, raise]
    have h1 : ∑ k, Sum.elim (0 : ι → ℝ) (Fin.cons (1 : ℝ) (0 : Fin q → ℝ)) k *
        Sum.elim (0 : ι → ℝ) (Fin.cons (1 : ℝ) 0) k = 1 := by
      simp [Fintype.sum_sum_type, Fin.sum_univ_succ]
    have hs := Real.sin_sq_add_cos_sq (π * t)
    have hf := f.raise.2
    by_cases hi : i = a <;> by_cases hj : j = a
    · rw [hi, hj]
      simp only [if_pos]
      calc ∑ k, (Real.cos (π * t) • f.raise.1 a +
            Real.sin (π * t) • Sum.elim (0 : ι → ℝ) (Fin.cons 1 0 : Fin (q + 1) → ℝ) : Ambient ι (q + 1)) k *
          (Real.cos (π * t) • f.raise.1 a +
            Real.sin (π * t) • Sum.elim (0 : ι → ℝ) (Fin.cons 1 0 : Fin (q + 1) → ℝ) : Ambient ι (q + 1)) k
          = Real.cos (π * t) ^ 2 * ∑ k, f.raise.1 a k * f.raise.1 a k +
            2 * Real.cos (π * t) * Real.sin (π * t) *
              ∑ k, f.raise.1 a k * Sum.elim (0 : ι → ℝ) (Fin.cons 1 0 : Fin (q + 1) → ℝ) k +
            Real.sin (π * t) ^ 2 * ∑ k, Sum.elim (0 : ι → ℝ) (Fin.cons 1 0 : Fin (q + 1) → ℝ) k *
              Sum.elim (0 : ι → ℝ) (Fin.cons 1 0 : Fin (q + 1) → ℝ) k := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
        _ = 1 := by rw [hf a a, h0, h1, if_pos rfl]; linarith
    · subst hi
      simp only [if_pos, if_neg hj, if_neg (Ne.symm hj), Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hf i j,
        mul_comm (Sum.elim (0 : ι → ℝ) (Fin.cons 1 0) _), h0 j]
      simp
    · subst hj
      simp only [if_pos, if_neg hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        mul_left_comm (f.raise.1 i _), Finset.sum_add_distrib, ← Finset.mul_sum, hf i j, h0 i]
      simp
    · simp only [if_neg hi, if_neg hj]
      exact hf i j⟩

theorem continuous_turn (a : ι) : Continuous fun p : I × Frame ι q => turn a p.1 p.2 := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have hr : Continuous fun p : I × Frame ι q => p.2.raise.1 :=
    continuous_subtype_val.comp (continuous_raise.comp continuous_snd)
  split_ifs
  · have ht : Continuous fun p : I × Frame ι q => π * (p.1 : ℝ) :=
      continuous_const.mul (continuous_subtype_val.comp continuous_fst)
    exact ((Real.continuous_cos.comp ht).smul ((continuous_apply a).comp hr)).add
      ((Real.continuous_sin.comp ht).smul continuous_const)
  · exact (continuous_apply i).comp hr

theorem turn_zero (a : ι) (f : Frame ι q) : turn a 0 f = f.raise :=
  Subtype.ext (funext fun i => by
    show (if i = a then _ else _) = _
    split_ifs with h <;> simp [h])

theorem turn_one (a : ι) {A : Matrix.orthogonalGroup ι ℝ}
    (hA : ∀ i j, A.1 i j = if i = j then (if i = a then -1 else 1) else 0) (f : Frame ι q) :
    turn a 1 f = A • f.raise :=
  Subtype.ext (funext fun i => by
    show (if i = a then _ else _) = _
    rw [smul_coe]
    split_ifs with h <;> simp [hA, h])

/-- The turn commutes with the matrices that fix the coordinate `a`. -/
theorem turn_smul (a : ι) (t : I) {A : Matrix.orthogonalGroup ι ℝ}
    (hr : ∀ j, A.1 a j = if a = j then 1 else 0) (hc : ∀ j, A.1 j a = if a = j then 1 else 0)
    (f : Frame ι q) : turn a t (A • f) = A • turn a t f := by
  refine Subtype.ext (funext fun i => ?_)
  show (if i = a then _ else _) = _
  have hrow : ∀ v : ι → Ambient ι (q + 1), ∑ j, A.1 a j • v j = v a := fun v => by
    rw [Finset.sum_eq_single a (fun j _ hj => by simp [hr, Ne.symm hj]) (by simp)]
    simp [hr]
  rw [raise_smul, smul_coe, smul_coe]
  by_cases h : i = a
  · rw [if_pos h, h, smul_coe, hrow, hrow]
    simp [turn]
  · rw [if_neg h]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = a
    · subst hj; simp [hc, Ne.symm h]
    · simp [turn, hj]

end Frame

namespace ThomDatum.SphereFibration

variable {D : ThomDatum ι} (S : D.SphereFibration) (a : ι)

/-- The elements of the group of the family that fix the coordinate `a`. -/
def FixesCoord (h : D.K) : Prop :=
  h ∈ S.group ∧ ∀ j, (D.ρ h).1 a j = if a = j then 1 else 0

variable {S a} in
theorem FixesCoord.mul {g h : D.K} (hg : S.FixesCoord a g) (hh : S.FixesCoord a h) :
    S.FixesCoord a (g * h) :=
  ⟨mul_mem hg.1 hh.1, fun j => by simp [Matrix.mul_apply, hg.2, hh.2]⟩

variable {S a} in
theorem FixesCoord.inv {g : D.K} (hg : S.FixesCoord a g) : S.FixesCoord a g⁻¹ :=
  ⟨inv_mem hg.1, fun j => by
    rw [show (D.ρ g⁻¹).1 = Matrix.transpose (D.ρ g).1 by rw [map_inv]; rfl]
    exact column_of_row hg.2 j⟩

/-- Pairs of a point of `EK` and a frame in one orbit of the elements fixing `a`. -/
def lineSetoid (q : ℕ) : Setoid (UniversalSpace D.K × Frame ι q) where
  r x y := ∃ h, S.FixesCoord a h ∧ (h • x.1, D.ρ h • x.2) = y
  iseqv :=
    { refl := fun x => ⟨1, ⟨one_mem _, fun j => by simp [Matrix.one_apply]⟩, by simp⟩
      symm := by
        rintro x y ⟨h, hh, rfl⟩
        exact ⟨h⁻¹, hh.inv, by simp [← mul_smul]⟩
      trans := by
        rintro x y z ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
        exact ⟨h * g, hh.mul hg, by simp [mul_smul]⟩ }

/-- The map to the base of the family. -/
def forgetLine : Quotient (S.lineSetoid a q) → Quotient (S.orbitSetoid q) :=
  Quotient.lift S.orbitClass fun _ _ ⟨h, hh, e⟩ => Quotient.sound ⟨h, hh.1, e⟩

/-- Every unit vector is the `a`th row of an element of the group. -/
theorem exists_row_at (u : ι → ℝ) (hu : ∑ j, u j ^ 2 = 1) :
    ∃ h ∈ S.group, ∀ j, (D.ρ h).1 a j = u j := by
  obtain ⟨h₀, hh₀, e₀⟩ := S.exists_row (fun j => if a = j then 1 else 0) (by simp)
  obtain ⟨h, hh, e⟩ := S.exists_row u hu
  refine ⟨h₀⁻¹ * h, mul_mem (inv_mem hh₀) hh, fun j => ?_⟩
  have hc : ∀ i, (D.ρ h₀).1 i a = if S.last = i then 1 else 0 := by
    intro i
    have e' := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff ι ℝ).1 (D.ρ h₀).2) i) S.last
    simpa [Matrix.mul_apply, e₀, Matrix.one_apply, eq_comm] using e'
  rw [map_mul, Submonoid.coe_mul, show (D.ρ h₀⁻¹).1 = Matrix.transpose (D.ρ h₀).1 by
    rw [map_inv]; rfl, Matrix.mul_apply]
  simp [Matrix.transpose_apply, hc, e]

/-- The orthogonal projection on the span of the frame, over the base. -/
def spanProjection (b : Quotient (S.orbitSetoid q)) (x : Ambient ι q) : Ambient ι q :=
  Quotient.liftOn b (fun p => x - perp p.2 x) fun p p' ⟨h, _, e⟩ => by
    subst e
    show _ = x - perp (D.ρ h • p.2) x
    rw [perp_smul]

theorem spanProjection_orbitClass (p : UniversalSpace D.K × Frame ι q) (x : Ambient ι q) :
    S.spanProjection (S.orbitClass p) x = ∑ i, frameCoord p.2 x i • p.2.1 i :=
  sub_sub_cancel x _

theorem continuous_spanProjection :
    Continuous fun z : Quotient (S.orbitSetoid q) × Ambient ι q => S.spanProjection z.1 z.2 :=
  (S.isOpenQuotientMap_orbitClass.prodMap IsOpenQuotientMap.id).isQuotientMap.continuous_iff.2
    (continuous_snd.sub (continuous_perp.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))

theorem frameCoord_add (f : Frame ι q) (x y : Ambient ι q) :
    frameCoord f (x + y) = frameCoord f x + frameCoord f y :=
  funext fun i => by simp [frameCoord, mul_add, Finset.sum_add_distrib]

theorem frameCoord_const_smul (f : Frame ι q) (c : ℝ) (x : Ambient ι q) :
    frameCoord f (c • x) = c • frameCoord f x :=
  funext fun i => by
    simp [frameCoord, Finset.mul_sum, mul_left_comm, -Fintype.sum_sum_type]

/-- The projection on the span of the frame as a linear map. -/
def spanMap (b : Quotient (S.orbitSetoid q)) : Ambient ι q →L[ℝ] Ambient ι q :=
  LinearMap.toContinuousLinearMap
    { toFun := S.spanProjection b
      map_add' := fun x y => by
        induction b using Quotient.inductionOn with
        | _ p =>
          change S.spanProjection (S.orbitClass p) _ = S.spanProjection (S.orbitClass p) _ +
            S.spanProjection (S.orbitClass p) _
          simp [spanProjection_orbitClass, frameCoord_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        induction b using Quotient.inductionOn with
        | _ p =>
          change S.spanProjection (S.orbitClass p) _ = c • S.spanProjection (S.orbitClass p) _
          simp [spanProjection_orbitClass, frameCoord_const_smul, Finset.smul_sum, smul_smul] }

@[simp]
theorem spanMap_apply (b : Quotient (S.orbitSetoid q)) (x : Ambient ι q) :
    S.spanMap b x = S.spanProjection b x := rfl

theorem continuous_spanMap : Continuous (S.spanMap (q := q)) :=
  continuous_clm_apply.2 fun _ =>
    S.continuous_spanProjection.comp (continuous_id.prodMk continuous_const)

/-- On each fibre the projection has the rank of the frame. -/
theorem exists_isUnit_spanMap (b : Quotient (S.orbitSetoid q)) :
    ∃ (P : Ambient ι q →L[ℝ] Fin (Fintype.card ι) → ℝ)
      (J : (Fin (Fintype.card ι) → ℝ) →L[ℝ] Ambient ι q), IsUnit (P ∘L S.spanMap b ∘L J) := by
  induction b using Quotient.inductionOn with
  | _ p =>
    let e := Fintype.equivFin ι
    refine ⟨LinearMap.toContinuousLinearMap
      { toFun := fun x j => frameCoord p.2 x (e.symm j)
        map_add' := fun x y => by ext j; simp [frameCoord_add]
        map_smul' := fun c x => by ext j; simp [frameCoord_const_smul] },
      LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ fun j => p.2.1 (e.symm j)), ?_⟩
    convert isUnit_one
    refine ContinuousLinearMap.ext fun c => funext fun j => ?_
    have h : ∀ c' : ι → ℝ, frameCoord p.2 (∑ i, c' i • p.2.1 i) = c' := fun c' => funext fun i => by
      simp only [frameCoord, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp [mul_left_comm _ (c' _), ← Finset.mul_sum, p.2.sum_mul, -Fintype.sum_sum_type]
    change frameCoord p.2 (S.spanProjection (S.orbitClass p)
      (∑ j', c j' • p.2.1 (e.symm j'))) (e.symm j) = c j
    rw [spanProjection_orbitClass, h, ← e.sum_comp]
    simp [h]

/-- The points of the base with a vector not orthogonal to the frame. -/
def nonOrthogonal (q : ℕ) : Set (Quotient (S.orbitSetoid q) × Ambient ι q) :=
  {z | S.spanProjection z.1 z.2 ≠ 0}

theorem frameRadius_ne_zero {p : UniversalSpace D.K × Frame ι q} {x : Ambient ι q}
    (h : S.spanProjection (S.orbitClass p) x ≠ 0) : frameRadius p.2 x ≠ 0 := fun h0 => h (by
  have hc := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (frameCoord p.2 x i)).1
    ((Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ => sq_nonneg _)).1 h0)
  simp [spanProjection_orbitClass, fun i => (pow_eq_zero_iff two_ne_zero).1 (hc i (Finset.mem_univ i))])

/-- The elements of the group whose `a`th row is the direction of the vector in the frame. -/
def IsTurnedTo (z : ((UniversalSpace D.K × Frame ι q) × Ambient ι q) × S.group) : Prop :=
  ∀ j, frameRadius z.1.1.2 z.1.2 * (D.ρ (z.2 : D.K)).1 a j = frameCoord z.1.1.2 z.1.2 j

/-- The points upstairs with a vector not orthogonal to the frame. -/
abbrev Tilted (q : ℕ) :=
  {z : (UniversalSpace D.K × Frame ι q) × Ambient ι q //
    S.spanProjection (S.orbitClass z.1) z.2 ≠ 0}

theorem exists_isTurnedTo (z : S.Tilted q) : ∃ h, S.IsTurnedTo a (z.1, h) := by
  have hr := S.frameRadius_ne_zero z.2
  obtain ⟨h, hh, e⟩ := S.exists_row_at a
    (fun j => frameCoord z.1.1.2 z.1.2 j / frameRadius z.1.1.2 z.1.2) (by
      simp only [div_pow, ← Finset.sum_div]
      rw [frameRadius, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), div_self]
      intro h0
      exact hr (by rw [frameRadius, h0, Real.sqrt_zero]))
  exact ⟨⟨h, hh⟩, fun j => by rw [e]; exact mul_div_cancel₀ _ hr⟩

/-- A point turned by a chosen element. -/
def turnedClass (z : (UniversalSpace D.K × Frame ι q) × Ambient ι q) (h : S.group) :
    Quotient (S.lineSetoid a q) :=
  Quotient.mk _ ((h : D.K) • z.1.1, D.ρ (h : D.K) • z.1.2)

theorem turnedClass_eq {z : S.Tilted q} {g g' : S.group} (hg : S.IsTurnedTo a (z.1, g))
    (hg' : S.IsTurnedTo a (z.1, g')) : S.turnedClass a z.1 g = S.turnedClass a z.1 g' := by
  refine Quotient.sound ⟨g' * (g : D.K)⁻¹, ⟨mul_mem g'.2 (inv_mem g.2), fun j => ?_⟩, ?_⟩
  · have e1 : ∀ i, (D.ρ (g' : D.K)).1 a i = (D.ρ (g : D.K)).1 a i := fun i =>
      mul_left_cancel₀ (S.frameRadius_ne_zero z.2) ((hg' i).trans (hg i).symm)
    have h1 : (D.ρ (g : D.K) * D.ρ (g : D.K)⁻¹).1 a j = if a = j then 1 else 0 := by
      rw [← map_mul, mul_inv_cancel, map_one]
      simp [Matrix.one_apply]
    simp only [map_mul, Submonoid.coe_mul, Matrix.mul_apply] at h1 ⊢
    exact (Finset.sum_congr rfl fun i _ => by rw [e1]).trans h1
  · simp [← mul_smul]

theorem IsTurnedTo.mul {z : (UniversalSpace D.K × Frame ι q) × Ambient ι q} {k g : S.group}
    (h : S.IsTurnedTo a ((((k : D.K) • z.1.1, D.ρ (k : D.K) • z.1.2), z.2), g)) :
    S.IsTurnedTo a (z, g * k) := fun j => by
  have h' : ∀ i, frameRadius z.1.2 z.2 * (D.ρ (g : D.K)).1 a i =
      (D.ρ (k : D.K)).1.mulVec (frameCoord z.1.2 z.2) i := fun i => by
    rw [← frameCoord_smul, ← frameRadius_smul (D.ρ (k : D.K))]
    exact h i
  have hk := (Matrix.mem_orthogonalGroup_iff' ι ℝ).1 (D.ρ (k : D.K)).2
  calc frameRadius z.1.2 z.2 * (D.ρ ((g * k : S.group) : D.K)).1 a j
      = ∑ i, (D.ρ (k : D.K)).1.mulVec (frameCoord z.1.2 z.2) i * (D.ρ (k : D.K)).1 i j := by
        simp only [Subgroup.coe_mul, map_mul, Submonoid.coe_mul, Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [← h', mul_assoc]
    _ = (Matrix.transpose (D.ρ (k : D.K)).1 * (D.ρ (k : D.K)).1).mulVec
          (frameCoord z.1.2 z.2) j := by
        rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun i _ => by rw [Matrix.transpose_apply, mul_comm]
    _ = frameCoord z.1.2 z.2 j := by rw [hk, Matrix.one_mulVec]

/-- A point of the base with a vector not orthogonal to the frame lifts continuously to the orbits
of the elements fixing `a`. -/
theorem exists_lineLift : ∃ l : C(S.nonOrthogonal q, Quotient (S.lineSetoid a q)),
    ∀ z, S.forgetLine a (l z) = z.1.1 := by
  have : CompactSpace S.group := isCompact_iff_compactSpace.1 S.isClosed_group.isCompact
  let R : Set (S.Tilted q × S.group) := {p | S.IsTurnedTo a (p.1.1, p.2)}
  have hR : IsClosed R := by
    have h2 : Continuous fun p : S.Tilted q × S.group => (p.1.1.1.2, p.1.1.2) :=
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd).comp
        (continuous_subtype_val.comp continuous_fst)
    simp only [R, IsTurnedTo, Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq ((continuous_frameRadius.comp h2).mul
      ((continuous_coord_ρ (D := D) a j).comp (continuous_subtype_val.comp continuous_snd)))
      ((continuous_frameCoord j).comp h2)
  have hπ : IsQuotientMap fun p : R => p.1.1 := by
    refine IsClosedMap.isQuotientMap (isClosedMap_fst_of_compactSpace.comp
      hR.isClosedEmbedding_subtypeVal.isClosedMap)
      (continuous_fst.comp continuous_subtype_val) fun z => ?_
    obtain ⟨h, hh⟩ := S.exists_isTurnedTo a z
    exact ⟨⟨(z, h), hh⟩, rfl⟩
  let Λ : S.Tilted q → Quotient (S.lineSetoid a q) := fun z =>
    S.turnedClass a z.1 (S.exists_isTurnedTo a z).choose
  have hΛ : Continuous Λ := hπ.continuous_iff.2 ((continuous_quotient_mk'.comp
    (f := fun p : R => ((p.1.2 : D.K) • p.1.1.1.1.1, D.ρ (p.1.2 : D.K) • p.1.1.1.1.2)) (by
      refine ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).smul
        (continuous_fst.comp (continuous_fst.comp (continuous_subtype_val.comp
          (continuous_fst.comp continuous_subtype_val))))).prodMk ?_
      refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun k => ?_) _
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact continuous_finsetSum _ fun l _ =>
        ((continuous_coord_ρ (D := D) i l).comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).mul
        ((Frame.continuous_coord l k).comp (continuous_snd.comp (continuous_fst.comp
          (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))))))).congr
      fun p => S.turnedClass_eq a p.2 (S.exists_isTurnedTo a p.1.1).choose_spec)
  let down : (UniversalSpace D.K × Frame ι q) × Ambient ι q →
      Quotient (S.orbitSetoid q) × Ambient ι q := Prod.map S.orbitClass id
  have hq : IsQuotientMap ((S.nonOrthogonal q).restrictPreimage down) :=
    (S.isOpenQuotientMap_orbitClass.prodMap IsOpenQuotientMap.id).isQuotientMap.restrictPreimage_isOpen
      (isOpen_ne_fun S.continuous_spanProjection continuous_const)
  have hc : Function.FactorsThrough (⟨fun z => Λ ⟨z.1, z.2⟩, hΛ.comp
      (Continuous.subtype_mk continuous_subtype_val _)⟩ :
        C(down ⁻¹' S.nonOrthogonal q, Quotient (S.lineSetoid a q)))
      ((S.nonOrthogonal q).restrictPreimage down) := by
    rintro ⟨⟨p, x⟩, hp⟩ ⟨⟨p', x'⟩, hp'⟩ e
    obtain ⟨e1, rfl⟩ := Prod.mk.inj (congrArg Subtype.val e)
    obtain ⟨k, hk, rfl⟩ := Quotient.exact e1
    show S.turnedClass a (p, x) _ = S.turnedClass a ((k • p.1, D.ρ k • p.2), x) _
    rw [S.turnedClass_eq a (z := ⟨(p, x), hp⟩) (S.exists_isTurnedTo a _).choose_spec
      (IsTurnedTo.mul S a (k := ⟨k, hk⟩)
        (S.exists_isTurnedTo a ⟨((k • p.1, D.ρ k • p.2), x), hp'⟩).choose_spec)]
    simp [turnedClass, mul_smul]
  let downMap : C(down ⁻¹' S.nonOrthogonal q, S.nonOrthogonal q) :=
    ⟨(S.nonOrthogonal q).restrictPreimage down, hq.continuous⟩
  refine ⟨IsQuotientMap.lift (f := downMap) hq _ hc, fun z => ?_⟩
  obtain ⟨w, rfl⟩ := hq.surjective z
  rw [show IsQuotientMap.lift (f := downMap) hq _ hc
      ((S.nonOrthogonal q).restrictPreimage down w) = Λ ⟨w.1, w.2⟩ from
    ContinuousMap.congr_fun (IsQuotientMap.lift_comp (f := downMap) hq _ hc) w]
  exact (Quotient.sound ⟨_, (S.exists_isTurnedTo a ⟨w.1, w.2⟩).choose.2, rfl⟩ :
    S.orbitClass w.1.1 = _).symm

/-- Suspending a point of the base. -/
def raiseOrbit : Quotient (S.orbitSetoid q) → Quotient (S.orbitSetoid (q + 1)) :=
  Quotient.lift (fun p => S.orbitClass (p.1, p.2.raise)) fun p p' ⟨h, hh, e⟩ => by
    subst e
    exact Quotient.sound ⟨h, hh, Prod.ext rfl (Frame.raise_smul _ _).symm⟩

/-- Translation of the base by a symmetry. -/
def smulOrbit (g : S.symmetries) : Quotient (S.orbitSetoid q) → Quotient (S.orbitSetoid q) :=
  Quotient.map (fun p => ((g : D.K) • p.1, D.ρ (g : D.K) • p.2)) fun _ _ ⟨x, hx, e⟩ =>
    ⟨g * x * (g : D.K)⁻¹, (g.2.1 x).2 hx, by simp [← e, ← mul_smul, ← map_mul]⟩

/-- A homotopy of `EK` commuting with the elements fixing `a`, with the turn of the frame, on
their orbits. -/
def turnOrbit (η : C(I × UniversalSpace D.K, UniversalSpace D.K))
    (hs : ∀ h, S.FixesCoord a h → ∀ t x, η (t, h • x) = h • η (t, x))
    (z : I × Quotient (S.lineSetoid a q)) : Quotient (S.orbitSetoid (q + 1)) :=
  Quotient.liftOn z.2 (fun p => S.orbitClass (η (z.1, p.1), Frame.turn a z.1 p.2))
    fun p _ ⟨h, hh, e⟩ => Quotient.sound ⟨h, hh.1, Prod.ext
      ((hs h hh z.1 p.1).symm.trans (congrArg (fun w => η (z.1, w)) (congrArg Prod.fst e)))
      ((Frame.turn_smul a z.1 hh.2 (column_of_row hh.2) p.2).symm.trans
        (congrArg (Frame.turn a z.1) (congrArg Prod.snd e)))⟩

theorem continuous_turnOrbit (η : C(I × UniversalSpace D.K, UniversalSpace D.K))
    (hs : ∀ h, S.FixesCoord a h → ∀ t x, η (t, h • x) = h • η (t, x)) :
    Continuous (S.turnOrbit a (q := q) η hs) := by
  refine isQuotientMap_quotient_mk'.continuous_lift_prod_right (g := S.turnOrbit a η hs) ?_
  have h1 : Continuous fun z : I × (UniversalSpace D.K × Frame ι q) => η (z.1, z.2.1) :=
    η.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have h2 : Continuous fun z : I × (UniversalSpace D.K × Frame ι q) =>
      Frame.turn a z.1 z.2.2 :=
    (Frame.continuous_turn a).comp
      (f := fun z : I × (UniversalSpace D.K × Frame ι q) => (z.1, z.2.2))
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  exact S.isOpenQuotientMap_orbitClass.continuous.comp
    (f := fun z : I × (UniversalSpace D.K × Frame ι q) =>
      (η (z.1, z.2.1), Frame.turn a z.1 z.2.2)) (h1.prodMk h2)

/-- A symmetry that commutes with the elements fixing `a` and reverses the coordinate `a` alone
translates the orbits of these elements homotopically to the suspension, over the base. -/
theorem exists_lineHomotopy (g : S.symmetries)
    (hg : ∀ h, S.FixesCoord a h → Commute (g : D.K) h)
    (hρ : ∀ i j, (D.ρ (g : D.K)).1 i j = if i = j then (if i = a then -1 else 1) else 0) :
    ∃ J : C(I × Quotient (S.lineSetoid a q), Quotient (S.orbitSetoid (q + 1))),
      (∀ b, J (0, b) = S.raiseOrbit (S.forgetLine a b)) ∧
        ∀ b, J (1, b) = S.raiseOrbit (S.smulOrbit g (S.forgetLine a b)) := by
  obtain ⟨η, h0, h1, hs⟩ := UniversalSpace.exists_equivariant_homotopy
    ⟨fun e : UniversalSpace D.K => (g : D.K) • e, continuous_const_smul _⟩ {h | S.FixesCoord a h}
    fun h hh e => by
      show (g : D.K) • h • e = h • (g : D.K) • e
      rw [← mul_smul, (hg h hh).eq, mul_smul]
  have hs' : ∀ h, S.FixesCoord a h → ∀ t x, η (t, h • x) = h • η (t, x) := hs
  refine ⟨⟨_, S.continuous_turnOrbit a η hs'⟩, fun b => ?_, fun b => ?_⟩
  · induction b using Quotient.inductionOn with
    | _ p =>
      exact congrArg S.orbitClass (Prod.ext (h0 p.1) (Frame.turn_zero a p.2))
  · induction b using Quotient.inductionOn with
    | _ p =>
      exact congrArg S.orbitClass (Prod.ext (h1 p.1)
        ((Frame.turn_one a hρ p.2).trans (Frame.raise_smul (D.ρ (g : D.K)) p.2).symm))

end ThomDatum.SphereFibration

end StableHomotopy

end Canon

end
