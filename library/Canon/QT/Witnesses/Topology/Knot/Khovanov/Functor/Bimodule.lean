import Canon.Topology.Knot.Khovanov.Functor.Bimodule
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

noncomputable section

open Set Topology CategoryTheory Real
open scoped ContDiff TensorProduct

namespace QT.Witnesses.Topology.Knot.Khovanov.Functor.Bimodule

open _root_.Khovanov

/-- `t ↦ (c + cos 2πt / 4, 1/2 + sin 2πt / 4)`. -/
def circLoop (c : ℝ) (t : ℝ) : ℝ × ℝ := (c + cos (2 * π * t) / 4, 1 / 2 + sin (2 * π * t) / 4)

theorem continuous_circLoop (c : ℝ) : Continuous (circLoop c) := by
  unfold circLoop; fun_prop

theorem contDiff_circLoop (c : ℝ) : ContDiff ℝ ∞ (circLoop c) := by
  unfold circLoop; fun_prop

theorem periodic_circLoop (c : ℝ) : Function.Periodic (circLoop c) 1 := fun t => by
  simp only [circLoop, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]

theorem immersion_circLoop (c s : ℝ) :
    deriv (fun s => (circLoop c s).1) s ≠ 0 ∨ deriv (fun s => (circLoop c s).2) s ≠ 0 := by
  have h1 : deriv (fun s => (circLoop c s).1) s = -sin (2 * π * s) * (2 * π * 1) / 4 :=
    ((((hasDerivAt_cos _).comp s ((hasDerivAt_id s).const_mul (2 * π))).div_const 4).const_add
      c).deriv
  have h2 : deriv (fun s => (circLoop c s).2) s = cos (2 * π * s) * (2 * π * 1) / 4 :=
    ((((hasDerivAt_sin _).comp s ((hasDerivAt_id s).const_mul (2 * π))).div_const 4).const_add
      (1 / 2)).deriv
  rw [h1, h2]
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  have hs : sin (2 * π * s) * π = 0 := by linarith [hc.1]
  have hc' : cos (2 * π * s) * π = 0 := by linarith [hc.2]
  have hs0 := (mul_eq_zero.1 hs).resolve_right pi_ne_zero
  have hc0 := (mul_eq_zero.1 hc').resolve_right pi_ne_zero
  have := sin_sq_add_cos_sq (2 * π * s)
  rw [hs0, hc0] at this
  norm_num at this

theorem fst_circLoop_mem (c t : ℝ) : (circLoop c t).1 ∈ Icc (c - 1 / 4) (c + 1 / 4) := by
  simp only [circLoop, mem_Icc]
  constructor <;> linarith [neg_one_le_cos (2 * π * t), cos_le_one (2 * π * t)]

/-- Equal points on the same circle come from parameters differing by an integer. -/
theorem circLoop_inj {c c' s s' : ℝ} (h : circLoop c s = circLoop c' s') (hc : c = c') :
    ∃ k : ℤ, s' = s + k := by
  subst hc
  have hcs : cos (2 * π * s') = cos (2 * π * s) := by
    have := congrArg Prod.fst h; simp only [circLoop] at this; linarith
  have hsn : sin (2 * π * s') = sin (2 * π * s) := by
    have := congrArg Prod.snd h; simp only [circLoop] at this; linarith
  have he : Complex.exp (↑(2 * π * s') * Complex.I) = Complex.exp (↑(2 * π * s) * Complex.I) := by
    apply Complex.ext <;>
      simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hcs, hsn]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  refine ⟨k, ?_⟩
  have him := congrArg Complex.im hk
  simp at him
  have : (s' - (s + k)) * π = 0 := by linarith
  linarith [(mul_eq_zero.1 this).resolve_right pi_ne_zero]

theorem snd_circLoop_mem (c t : ℝ) : (circLoop c t).2 ∈ Ioo (0 : ℝ) 1 := by
  simp only [circLoop, mem_Ioo]
  constructor <;> linarith [neg_one_le_sin (2 * π * t), sin_le_one (2 * π * t)]

/-- The circle about `(c, 1/2)` lies in the open disc of radius `1` about `(1/2, 1/2)` when
`|c - 1/2| ≤ 1/2`. -/
theorem circLoop_mem_disc {c : ℝ} (hc : |c - 1 / 2| ≤ 1 / 2) (t : ℝ) :
    (circLoop c t).1 ^ 2 - (circLoop c t).1 + (circLoop c t).2 ^ 2 - (circLoop c t).2 + 1 / 2
      < 1 := by
  have h := sin_sq_add_cos_sq (2 * π * t)
  have h1 := abs_le.1 hc
  have hcos := abs_le.1 (abs_cos_le_one (2 * π * t))
  simp only [circLoop]
  nlinarith [mul_le_mul_of_nonneg_left hcos.2 (by linarith : (0 : ℝ) ≤ c - 1 / 2 + 1 / 2),
    mul_le_mul_of_nonneg_left hcos.2 (by linarith : (0 : ℝ) ≤ 1 / 2 - (c - 1 / 2))]

theorem notMem_markedPoints_zero {x : ℝ × ℝ} : x ∉ FlatTangle.markedPoints 0 0 := by
  rintro ⟨k, h⟩; rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> omega

/-- `k` circles of radius `1/4` at height `1/2` about the centres `(c j, 1/2)`, at least `1`
apart: a parametrised flat `(0, 0)`-tangle. -/
def circlesEmbedding (k : ℕ) (c : Fin k → ℝ) (hc : ∀ j j', |c j - c j'| < 1 → j = j') :
    FlatTangleEmbedding 0 0 where
  nA := 0
  nL := k
  arc := fun i => i.elim0
  loop j := circLoop (c j)
  smooth_arc := fun i => i.elim0
  smooth_loop j := contDiff_circLoop _
  periodic j := periodic_circLoop _
  immersion_arc := fun i => i.elim0
  immersion_loop j s := immersion_circLoop _ s
  arc_inj := fun i => i.elim0
  loop_inj j j' s s' h := by
    have hj : j = j' := hc j j' (by
      have h1 := fst_circLoop_mem (c j) s
      have h2 := fst_circLoop_mem (c j') s'
      rw [h] at h1
      rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
    subst hj
    exact ⟨rfl, circLoop_inj h rfl⟩
  arc_ne_loop := fun i => i.elim0
  arc_mem := fun i => i.elim0
  loop_mem _ s := snd_circLoop_mem _ s
  ends x := ⟨fun h => absurd h notMem_markedPoints_zero, fun ⟨i, _⟩ => i.elim0⟩
  vertical := fun i => i.elim0

theorem circlesEmbedding_image (k : ℕ) (c : Fin k → ℝ) (hc) :
    (circlesEmbedding k c hc).image = ⋃ j, range (circLoop (c j)) := by
  simp [FlatTangleEmbedding.image, circlesEmbedding]

/-- The `0`-resolution `D(∅)` of the kink: the circles about `(0, 1/2)` and `(1, 1/2)`. -/
def twoCircles : FlatTangle 0 0 :=
  let p := circlesEmbedding 2 (fun j => (j : ℝ)) fun j j' h => by
    fin_cases j <;> fin_cases j' <;> first | rfl | norm_num at h
  ⟨p.image, p, rfl⟩

/-- The `1`-resolution `D({a})` of the kink: the circle about `(1/2, 1/2)`. -/
def oneCircle : FlatTangle 0 0 :=
  let p := circlesEmbedding 1 (fun _ => 1 / 2) fun j j' _ => Subsingleton.elim j j'
  ⟨p.image, p, rfl⟩

theorem twoCircles_carrier :
    twoCircles.carrier = range (circLoop 0) ∪ range (circLoop 1) := by
  simp only [twoCircles, circlesEmbedding_image]
  ext x; simp [Fin.exists_fin_two]

theorem oneCircle_carrier : oneCircle.carrier = range (circLoop (1 / 2)) := by
  simp only [oneCircle, circlesEmbedding_image]
  ext x; simp

/-- The number of connected components of a planar set. -/
def componentCount (S : Set (ℝ × ℝ)) : ℕ :=
  {K | ∃ q ∈ S, K = connectedComponentIn S q}.ncard

theorem componentCount_of_isPreconnected {S : Set (ℝ × ℝ)} (hS : _root_.IsPreconnected S)
    (hne : S.Nonempty) : componentCount S = 1 := by
  have : {K | ∃ q ∈ S, K = connectedComponentIn S q} = {S} := by
    ext K
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨q, hq, rfl⟩; exact hS.connectedComponentIn hq
    · rintro rfl; obtain ⟨q, hq⟩ := hne; exact ⟨q, hq, (hS.connectedComponentIn hq).symm⟩
  rw [componentCount, this, ncard_singleton]

theorem connectedComponentIn_union_left {A B U V : Set (ℝ × ℝ)} (hA : _root_.IsPreconnected A)
    (hAU : A ⊆ U) (hBV : B ⊆ V) (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V) {q : ℝ × ℝ}
    (hq : q ∈ A) : connectedComponentIn (A ∪ B) q = A := by
  refine Subset.antisymm (fun x hx => ?_) (hA.subset_connectedComponentIn hq subset_union_left)
  have hsub : connectedComponentIn (A ∪ B) q ⊆ U :=
    (isPreconnected_connectedComponentIn).subset_left_of_subset_union hU hV hUV
      ((connectedComponentIn_subset _ _).trans (union_subset_union hAU hBV))
      ⟨q, mem_connectedComponentIn (Or.inl hq), hAU hq⟩
  rcases connectedComponentIn_subset _ _ hx with h | h
  · exact h
  · exact absurd (hBV h) (hUV.notMem_of_mem_left (hsub hx))

theorem componentCount_union {A B U V : Set (ℝ × ℝ)} (hA : _root_.IsPreconnected A)
    (hB : _root_.IsPreconnected B) (hAne : A.Nonempty) (hBne : B.Nonempty) (hAU : A ⊆ U)
    (hBV : B ⊆ V)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V) : componentCount (A ∪ B) = 2 := by
  have hAB : A ≠ B := fun h => by
    obtain ⟨a, ha⟩ := hAne
    exact hUV.notMem_of_mem_left (hAU ha) (hBV (h ▸ ha))
  have : {K | ∃ q ∈ A ∪ B, K = connectedComponentIn (A ∪ B) q} = {A, B} := by
    ext K
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨q, hq | hq, rfl⟩
      · exact Or.inl (connectedComponentIn_union_left hA hAU hBV hU hV hUV hq)
      · right; rw [union_comm]
        exact connectedComponentIn_union_left hB hBV hAU hV hU hUV.symm hq
    · rintro (rfl | rfl)
      · obtain ⟨q, hq⟩ := hAne
        exact ⟨q, Or.inl hq, (connectedComponentIn_union_left hA hAU hBV hU hV hUV hq).symm⟩
      · obtain ⟨q, hq⟩ := hBne
        refine ⟨q, Or.inr hq, ?_⟩
        rw [union_comm]
        exact (connectedComponentIn_union_left hB hBV hAU hV hU hUV.symm hq).symm
  rw [componentCount, this, ncard_pair hAB]

theorem componentCount_twoCircles : componentCount twoCircles.carrier = 2 := by
  rw [twoCircles_carrier]
  refine componentCount_union (isPreconnected_range (continuous_circLoop 0))
    (isPreconnected_range (continuous_circLoop 1)) (range_nonempty _) (range_nonempty _)
    (U := {x | x.1 < 1 / 2}) (V := {x | 1 / 2 < x.1}) ?_ ?_
    (isOpen_lt continuous_fst continuous_const) (isOpen_lt continuous_const continuous_fst) ?_
  · rintro _ ⟨t, rfl⟩; have := fst_circLoop_mem 0 t; simp only [mem_ofPred_eq]; linarith [this.2]
  · rintro _ ⟨t, rfl⟩; have := fst_circLoop_mem 1 t; simp only [mem_ofPred_eq]; linarith [this.1]
  · exact Set.disjoint_left.2 fun x h1 h2 => by
      simp only [mem_ofPred_eq] at h1 h2; linarith

theorem componentCount_oneCircle : componentCount oneCircle.carrier = 1 := by
  rw [oneCircle_carrier]
  exact componentCount_of_isPreconnected (isPreconnected_range (continuous_circLoop _))
    (range_nonempty _)

/-- Khovanov's Frobenius algebra `A = ℤ[X]/(X²)`. -/
abbrev KhA : Type := DualNumber ℤ

/-- The bimodule ring `ℤ ⊗ ℤᵒᵖ` of `(ℤ, ℤ)`-bimodules. -/
abbrev BiZ : Type := ℤ ⊗[ℤ] MulOpposite ℤ

/-- `ℤ ⊗ ℤᵒᵖ → ℤ`: a `(ℤ, ℤ)`-bimodule is a `ℤ`-module. -/
def biZToInt : BiZ →+* ℤ :=
  (RingEquiv.toOpposite ℤ).symm.toRingHom.comp
    (Algebra.TensorProduct.lid ℤ (MulOpposite ℤ)).toRingEquiv.toRingHom

/-- `A^{⊗k}` as a `(ℤ, ℤ)`-bimodule, i.e. a module over `ℤ ⊗ ℤᵒᵖ`. -/
def tensorPow (k : ℕ) : ModuleCat.{0} BiZ :=
  (ModuleCat.restrictScalars biZToInt).obj (ModuleCat.of ℤ (⨂[ℤ] _ : Fin k, KhA))

/-- Khovanov's `F(T)` of a flat `(0, 0)`-tangle `T`: `A^{⊗k}`, `k` the number of circles. -/
def flatBimodule (T : FlatTangle 0 0) : ModuleCat.{0} BiZ := tensorPow (componentCount T.carrier)

/-- The multiplication `m : A ⊗ A → A` of `A`. -/
def mulLinear : (⨂[ℤ] _ : Fin 2, KhA) →ₗ[ℤ] (⨂[ℤ] _ : Fin 1, KhA) :=
  (PiTensorProduct.subsingletonEquiv (R := ℤ) (s := fun _ : Fin 1 => KhA) 0).symm.toLinearMap ∘ₗ
    PiTensorProduct.lift (MultilinearMap.mkPiAlgebra ℤ (Fin 2) KhA)

/-- `m` as a map of bimodules `A^{⊗2} → A^{⊗1}`. -/
def mulHom : tensorPow 2 ⟶ tensorPow 1 :=
  (ModuleCat.restrictScalars biZToInt).map (ModuleCat.ofHom mulLinear)

theorem mulLinear_tprod (v : Fin 2 → KhA) :
    mulLinear (PiTensorProduct.tprod ℤ v) =
      (PiTensorProduct.subsingletonEquiv (R := ℤ) (s := fun _ : Fin 1 => KhA) 0).symm
        (v 0 * v 1) := by
  simp [mulLinear, MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_two]

/-- The resolutions of the kink: `D(∅)` two circles, `D({a})` one circle. -/
def kinkRes (L : Finset Unit) : FlatTangle 0 0 := if L = ∅ then twoCircles else oneCircle

theorem flatBimodule_kinkRes_empty : flatBimodule (kinkRes ∅) = tensorPow 2 := by
  rw [kinkRes, if_pos rfl, flatBimodule, componentCount_twoCircles]

theorem flatBimodule_kinkRes_insert (a : Unit) (L : Finset Unit) :
    flatBimodule (kinkRes (insert a L)) = tensorPow 1 := by
  simp only [kinkRes, if_neg (Finset.insert_ne_empty a L), flatBimodule,
    componentCount_oneCircle]

theorem eq_empty_of_notMem {a : Unit} {L : Finset Unit} (h : a ∉ L) : L = ∅ :=
  Finset.eq_empty_of_forall_notMem fun x hx => h (Subsingleton.elim x a ▸ hx)

/-- The disc `U a` of radius `1` about `(1/2, 1/2)`, containing both resolutions. -/
def kinkDisc : Set (ℝ × ℝ) := {x | x.1 ^ 2 - x.1 + x.2 ^ 2 - x.2 + 1 / 2 < 1}

theorem isOpen_kinkDisc : IsOpen kinkDisc :=
  isOpen_lt (by fun_prop) continuous_const

theorem kinkRes_subset (L : Finset Unit) : (kinkRes L).carrier ⊆ kinkDisc := by
  unfold kinkRes
  split_ifs
  · rw [twoCircles_carrier]
    rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact circLoop_mem_disc (by norm_num [abs_of_neg]) t
    · exact circLoop_mem_disc (by norm_num [abs_of_pos]) t
  · rw [oneCircle_carrier]
    rintro _ ⟨t, rfl⟩
    exact circLoop_mem_disc (by norm_num) t

/-- The edge map of the kink cube is Khovanov's multiplication: `1 ⊗ X ↦ X`. Catches a cube whose
edge map is zero. -/
theorem mulLinear_one_eps :
    mulLinear (PiTensorProduct.tprod ℤ ![1, DualNumber.eps]) =
      (PiTensorProduct.subsingletonEquiv (R := ℤ) (s := fun _ : Fin 1 => KhA) 0).symm
        DualNumber.eps := by
  rw [mulLinear_tprod]; simp

end QT.Witnesses.Topology.Knot.Khovanov.Functor.Bimodule
