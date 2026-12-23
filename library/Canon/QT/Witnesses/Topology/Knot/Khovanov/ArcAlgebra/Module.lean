import Canon.Topology.Knot.Khovanov.ArcAlgebra.Module
import Canon.Topology.Knot.Khovanov.ArcAlgebra.Module.Sanity

noncomputable section

open scoped TensorProduct DirectSum Classical
open PiTensorProduct Khovanov ArcAlgebra.Sanity

namespace QT.Witnesses.Topology.Knot.Khovanov.ArcAlgebra.Module

/-- There is exactly one crossingless matching of `2` points. -/
instance : Subsingleton (CrossinglessMatching 1) :=
  ⟨fun a b => by
    obtain ⟨pa, ia, na, ca⟩ := a
    obtain ⟨pb, ib, nb, cb⟩ := b
    obtain rfl : pa = pb := funext fun i => by
      have h1 := na i
      have h2 := nb i
      revert h1 h2
      generalize pa i = x
      generalize pb i = y
      revert x y i
      decide
    rfl⟩

/-- `⨂ᵢ xᵢ ↦ ∏ᵢ xᵢ` on every summand: at `n = 1` the identification `H¹ ≅ A`. -/
def toA : ArcRing 1 →ₗ[ℤ] DualNumber ℤ :=
  DirectSum.toModule ℤ _ _ fun _ => PiTensorProduct.lift (MultilinearMap.mkPiAlgebra ℤ _ _)

lemma toA_single (b a : CrossinglessMatching 1) (t : ArcAlgebra.Summand ℤ (DualNumber ℤ) b a) :
    toA (ArcAlgebra.single ℤ (DualNumber ℤ) b a t) =
      PiTensorProduct.lift (MultilinearMap.mkPiAlgebra ℤ _ _) t := by
  simp [toA, ArcAlgebra.single]

lemma toA_single_tprod (z : DualNumber ℤ) :
    toA (ArcAlgebra.single ℤ (DualNumber ℤ) arc1 arc1 (⨂ₜ[ℤ] _, z)) = z := by
  rw [toA_single, lift.tprod, MultilinearMap.mkPiAlgebra_apply, Fintype.prod_subsingleton _ q1]

/-- Every element of `H¹` is `z ∈ A` on the one circle of `W(a)a`. -/
lemma eq_single_toA (x : ArcRing 1) :
    x = ArcAlgebra.single ℤ (DualNumber ℤ) arc1 arc1 (⨂ₜ[ℤ] _, toA x) := by
  have h : (LinearMap.id : ArcRing 1 →ₗ[ℤ] ArcRing 1) =
      ArcAlgebra.single ℤ (DualNumber ℤ) arc1 arc1 ∘ₗ
        (subsingletonEquiv (R := ℤ) (s := fun _ => DualNumber ℤ) q1).symm.toLinearMap ∘ₗ toA := by
    refine DirectSum.linearMap_ext ℤ fun p => ?_
    obtain ⟨b, a⟩ := p
    obtain rfl : b = arc1 := Subsingleton.elim _ _
    obtain rfl : a = arc1 := Subsingleton.elim _ _
    refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe]
    rw [show DirectSum.lof ℤ _ _ (arc1, arc1) (PiTensorProduct.tprod ℤ f) =
      ArcAlgebra.single ℤ (DualNumber ℤ) arc1 arc1 (PiTensorProduct.tprod ℤ f) from rfl,
      toA_single, lift.tprod,
      MultilinearMap.mkPiAlgebra_apply, Fintype.prod_subsingleton _ q1]
    congr 1
    rw [LinearEquiv.eq_symm_apply, subsingletonEquiv_apply_tprod]
  have := congrArg (fun g : ArcRing 1 →ₗ[ℤ] ArcRing 1 => g x) h
  simp only [LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe] at this
  conv_lhs => rw [this]
  congr 1
  rw [LinearEquiv.symm_apply_eq, subsingletonEquiv_apply_tprod]

/-- `H¹ → A` is multiplicative (`H¹ ≅ A` as rings). -/
lemma toA_mul (x y : ArcRing 1) :
    toA (ArcAlgebra.mul (comul ℤ) x y) = toA x * toA y := by
  conv_lhs => rw [eq_single_toA x, eq_single_toA y]
  rw [mul_arc1, toA_single_tprod]

/-- `H¹ → A` is unital. -/
lemma toA_one : toA (ArcAlgebra.one ℤ (DualNumber ℤ) 1) = 1 := by
  have : Unique (CrossinglessMatching 1) := uniqueOfSubsingleton arc1
  rw [ArcAlgebra.one, finsum_unique, Subsingleton.elim (default : CrossinglessMatching 1) arc1,
    PiTensorProduct.one_def]
  exact toA_single_tprod 1

/-- The grading of `A{1}`: `1` in degree `0`, `X` in degree `2` (degree `1 - j` of `p`). -/
def deg (j : ℤ) : Submodule ℤ (DualNumber ℤ) := Khovanov.grading ℤ (1 - j)

lemma deg_eq (j : ℤ) : deg j = if j = 0 then Submodule.span ℤ {1} else
    if j = 2 then Submodule.span ℤ {DualNumber.eps} else ⊥ := by
  unfold deg Khovanov.grading
  by_cases h0 : j = 0
  · simp [h0]
  by_cases h2 : j = 2
  · simp [h2]
  rw [if_neg (by omega), if_neg (by omega), if_neg h0, if_neg h2]

lemma deg_le (j : ℤ) (hj : j ≠ 0) : deg j ≤ Submodule.span ℤ {DualNumber.eps} := by
  rw [deg_eq, if_neg hj]
  split_ifs
  · exact le_rfl
  · exact bot_le

lemma deg_le' (j : ℤ) (hj : j ≠ 2) : deg j ≤ Submodule.span ℤ {1} := by
  rw [deg_eq]
  split_ifs <;> first | exact le_rfl | exact bot_le

lemma disjoint_one_eps :
    Disjoint (Submodule.span ℤ {(1 : DualNumber ℤ)}) (Submodule.span ℤ {DualNumber.eps}) := by
  rw [Submodule.disjoint_def]
  intro v h1 h2
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 h2
  have h := congrArg TrivSqZeroExt.fst hb
  simp only [TrivSqZeroExt.fst_smul, DualNumber.fst_eps, TrivSqZeroExt.fst_one,
    smul_eq_mul, mul_one] at h
  simp [← h]

lemma isInternal_deg : DirectSum.IsInternal deg := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨iSupIndep_def.2 fun j => ?_, eq_top_iff.2 fun v _ => ?_⟩
  · by_cases h0 : j = 0
    · subst h0
      rw [deg_eq, if_pos rfl]
      exact disjoint_one_eps.mono_right (iSup₂_le fun k hk => deg_le k hk)
    by_cases h2 : j = 2
    · subst h2
      rw [deg_eq, if_neg (by decide), if_pos rfl]
      exact disjoint_one_eps.symm.mono_right (iSup₂_le fun k hk => deg_le' k hk)
    · rw [deg_eq, if_neg h0, if_neg h2]
      exact disjoint_bot_left
  · have hv : v = v.fst • (1 : DualNumber ℤ) + v.snd • DualNumber.eps := by
      ext <;> simp
    rw [hv]
    refine add_mem (Submodule.mem_iSup_of_mem 0 ?_) (Submodule.mem_iSup_of_mem 2 ?_)
    · rw [deg_eq, if_pos rfl]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [deg_eq, if_neg (by decide), if_pos rfl]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- `toA` carries degree `i` of `H¹` (`arcRingGrading`) into degree `i` of `A{1}`. -/
lemma toA_mem {i : ℤ} {x : ArcRing 1} (hx : x ∈ arcRingGrading 1 i) : toA x ∈ deg i := by
  have key : arcRingGrading 1 i ≤ (deg i).comap toA := by
    refine iSup_le fun p => ?_
    obtain ⟨b, a⟩ := p
    obtain rfl : b = arc1 := Subsingleton.elim _ _
    obtain rfl : a = arc1 := Subsingleton.elim _ _
    rw [Submodule.map_le_iff_le_comap, tensorGrading, Submodule.span_le]
    rintro _ ⟨w, d, hw, hd, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap]
    rw [toA_single, lift.tprod, MultilinearMap.mkPiAlgebra_apply, Fintype.prod_subsingleton _ q1]
    rw [Fintype.sum_subsingleton _ q1] at hd
    have := hw q1
    rw [hd] at this
    exact this
  exact key hx

/-- Degree `i` times degree `j` lies in degree `i + j` in `A{1}` (`X² = 0`). -/
lemma mul_mem_deg {i j : ℤ} {x v : DualNumber ℤ} (hx : x ∈ deg i) (hv : v ∈ deg j) :
    x * v ∈ deg (i + j) := by
  rw [deg_eq] at hx
  by_cases hi0 : i = 0
  · subst hi0
    rw [if_pos rfl] at hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [smul_mul_assoc, one_mul, zero_add]
    exact (deg j).smul_mem a hv
  by_cases hi2 : i = 2
  · subst hi2
    rw [if_neg (by decide), if_pos rfl] at hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [deg_eq] at hv
    by_cases hj0 : j = 0
    · subst hj0
      rw [if_pos rfl] at hv
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hv
      rw [add_zero, deg_eq, if_neg (by decide), if_pos rfl]
      exact Submodule.mem_span_singleton.2 ⟨a * b, by rw [smul_mul_smul_comm, mul_one]⟩
    by_cases hj2 : j = 2
    · subst hj2
      rw [if_neg (by decide), if_pos rfl] at hv
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hv
      rw [smul_mul_smul_comm, DualNumber.eps_mul_eps, smul_zero]
      exact zero_mem _
    · rw [if_neg hj0, if_neg hj2, Submodule.mem_bot] at hv
      rw [hv, mul_zero]
      exact zero_mem _
  · rw [if_neg hi0, if_neg hi2, Submodule.mem_bot] at hx
    rw [hx, zero_mul]
    exact zero_mem _

/-- `A = ℤ[X]/(X²)` is finitely generated over `ℤ`. -/
instance : Module.Finite ℤ (DualNumber ℤ) := inferInstanceAs (Module.Finite ℤ (ℤ × ℤ))

/-- The indecomposable projective `Pₐ = H¹ = A{1}` of `H¹-mod` (`n = 1`, `a = (01)`): `1` in
degree `0`, `X` in degree `2`, `H¹` acting by left multiplication. -/
def P1 : ArcModule 1 where
  carrier := DualNumber ℤ
  grading := deg
  isInternal := isInternal_deg
  act := LinearMap.mul ℤ (DualNumber ℤ) ∘ₗ toA
  act_mul x y v := by simp only [LinearMap.comp_apply, LinearMap.mul_apply', toA_mul, mul_assoc]
  act_one v := by simp only [LinearMap.comp_apply, LinearMap.mul_apply', toA_one, one_mul]
  act_mem _ _ _ _ hx hv := mul_mem_deg (toA_mem hx) hv
  finite := inferInstance

/-- The regular `(1, 1)`-bimodule `H¹ = A{1}`: `H¹` acting by multiplication on both sides. -/
def H1 : ArcBimodule 1 1 where
  carrier := DualNumber ℤ
  grading := deg
  isInternal := isInternal_deg
  actLeft := LinearMap.mul ℤ (DualNumber ℤ) ∘ₗ toA
  actRight := (LinearMap.mul ℤ (DualNumber ℤ)).compl₂ toA
  actLeft_mul x y v := by
    simp only [LinearMap.comp_apply, LinearMap.mul_apply', toA_mul, mul_assoc]
  actLeft_one v := by simp only [LinearMap.comp_apply, LinearMap.mul_apply', toA_one, one_mul]
  actRight_mul v x y := by
    simp only [LinearMap.compl₂_apply, LinearMap.mul_apply', toA_mul, mul_assoc]
  actRight_one v := by
    simp only [LinearMap.compl₂_apply, LinearMap.mul_apply', toA_one, mul_one]
  act_comm x v y := by
    simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.mul_apply', mul_assoc]
  actLeft_mem _ _ _ _ hx hv := mul_mem_deg (toA_mem hx) hv
  actRight_mem _ _ _ _ hv hy := mul_mem_deg hv (toA_mem hy)

/-- The regular `(A, A)`-bimodule `A = H¹`, `A = ℤ[X]/(X²)`, is sweet. -/
theorem S : IsSweetBimodule (DualNumber ℤ) (DualNumber ℤ) (DualNumber ℤ) :=
  Khovanov.ModuleSanity.isSweetBimodule_self _

/-- `P1` is not the zero module. -/
theorem nontrivial_P1 : Nontrivial P1.carrier := inferInstanceAs (Nontrivial (DualNumber ℤ))

end QT.Witnesses.Topology.Knot.Khovanov.ArcAlgebra.Module

