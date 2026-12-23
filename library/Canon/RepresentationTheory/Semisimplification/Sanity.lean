import Canon.Lemmas.ComplementaryLemmas.ReductiveEnvelope.SpecialLinear
import Canon.RepresentationTheory.Semisimplification
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Shrink
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SemisimplificationSanity

open scoped TensorProduct
open ReductiveEnvelope

universe u w

section Envelope

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

private theorem subsingletonEquiv_comp_map (a : V →ₗ[k] V) :
    (PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : Fin 1 => V) 0).toLinearMap ∘ₗ
      PiTensorProduct.map (fun _ : Fin 1 => a) =
    a ∘ₗ (PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : Fin 1 => V) 0).toLinearMap := by
  ext x
  simp [PiTensorProduct.subsingletonEquiv_apply_tprod]

private theorem map_fin_zero (a : V →ₗ[k] V) :
    PiTensorProduct.map (R := k) (fun _ : Fin 0 => a) = LinearMap.id := by
  ext x
  simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.id_coe,
    id_eq]
  congr 1
  funext i
  exact i.elim0

/-- If `G ⊆ GL(V)` centralises `N` with `N² = 0 ≠ N` and contains `1 + N`, then `G` is not its
own reductive envelope: `N` on `V^{⊗1}` is a nonzero negligible `G`-endomorphism. -/
theorem not_isReductiveEnvelope_self_of_unipotent (N : V →ₗ[k] V) (hN2 : N ∘ₗ N = 0)
    (hN : N ≠ 0) (G : Subgroup (LinearMap.GeneralLinearGroup k V))
    (hcomm : ∀ g ∈ G, (g : V →ₗ[k] V) ∘ₗ N = N ∘ₗ (g : V →ₗ[k] V))
    (u : LinearMap.GeneralLinearGroup k V) (hu : u ∈ G) (hu' : (u : V →ₗ[k] V) = 1 + N) :
    ¬ G.IsReductiveEnvelope G := by
  rintro ⟨-, -, hinj, -⟩
  set e := PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : Fin 1 => V) 0
  have hmap : ∀ a : V →ₗ[k] V, PiTensorProduct.map (fun _ : Fin 1 => a) =
      e.symm.toLinearMap ∘ₗ a ∘ₗ e.toLinearMap := by
    intro a
    ext x
    apply e.injective
    simp [e, PiTensorProduct.subsingletonEquiv_apply_tprod]
  have hequiv : IsEquivariant G (PiTensorProduct.map (fun _ : Fin 1 => N)) := by
    intro g hg
    simp only [tensorAct, ← PiTensorProduct.map_comp, hcomm g hg]
  have hneg : IsNegligible G (PiTensorProduct.map (fun _ : Fin 1 => N)) := by
    refine ⟨hequiv, fun h hh => ?_⟩
    set h' := e.toLinearMap ∘ₗ h ∘ₗ e.symm.toLinearMap
    have hc : h' ∘ₗ N = N ∘ₗ h' := by
      have H := hh u hu
      simp only [tensorAct, hmap, hu'] at H
      ext x
      have hx := congrArg e (LinearMap.congr_fun H (e.symm x))
      simpa [h'] using hx
    have htr : LinearMap.trace k _ (h ∘ₗ PiTensorProduct.map (fun _ : Fin 1 => N)) =
        LinearMap.trace k V (h' ∘ₗ N) := by
      rw [← LinearMap.trace_conj' _ e]
      congr 1
      ext x
      simp [h', hmap, LinearEquiv.conj_apply]
    rw [htr]
    refine (LinearMap.isNilpotent_trace_of_isNilpotent ⟨2, ?_⟩).eq_zero
    ext x
    have hz : N (h' (N x)) = 0 := by
      have := LinearMap.congr_fun hc (N x)
      simp only [LinearMap.comp_apply] at this
      rw [← this, show N (N x) = 0 by simpa using LinearMap.congr_fun hN2 x, map_zero]
    simp [pow_two, Module.End.mul_apply, hz]
  have h0 := hinj 1 1 _ hequiv hneg
  rw [hmap] at h0
  apply hN
  ext x
  simpa using LinearMap.congr_fun h0 (e.symm x)

/-- `GL(ℚ)` is not a reductive envelope of the trivial subgroup of `GL(ℚ)`: the identification
`ℚ^{⊗1} → ℚ^{⊗0}` is a non-negligible map with no `GL(ℚ)`-equivariant lift. -/
theorem not_isReductiveEnvelope_bot_top :
    ¬ (⊥ : Subgroup (LinearMap.GeneralLinearGroup ℚ ℚ)).IsReductiveEnvelope ⊤ := by
  rintro ⟨-, -, -, hsurj⟩
  set e1 := PiTensorProduct.subsingletonEquiv (R := ℚ) (s := fun _ : Fin 1 => ℚ) 0
  set e0 := PiTensorProduct.isEmptyEquiv (R := ℚ) (s := fun _ : Fin 0 => ℚ) (Fin 0)
  set f : ⨂[ℚ]^1 ℚ →ₗ[ℚ] ⨂[ℚ]^0 ℚ := (e1.trans e0.symm).toLinearMap
  have hbot : ∀ {m n : ℕ} (φ : ⨂[ℚ]^m ℚ →ₗ[ℚ] ⨂[ℚ]^n ℚ), IsEquivariant ⊥ φ := by
    intro m n φ g hg
    rw [Subgroup.mem_bot] at hg
    subst hg
    simp [tensorAct, Units.val_one, Module.End.one_eq_id, PiTensorProduct.map_id]
  obtain ⟨f', hf', -, hneg⟩ := hsurj 1 0 f (hbot f)
  let two : LinearMap.GeneralLinearGroup ℚ ℚ :=
    ⟨(2 : ℚ) • LinearMap.id, (2⁻¹ : ℚ) • LinearMap.id, by ext; norm_num, by ext; norm_num⟩
  have hf'0 : f' = 0 := by
    have h2 := hf' two (Subgroup.mem_top _)
    have hmap1 : tensorAct two 1 = (2 : ℚ) • LinearMap.id := by
      ext
      apply e1.injective
      simp [tensorAct, two, e1, PiTensorProduct.subsingletonEquiv_apply_tprod]
    rw [hmap1, show tensorAct two 0 = LinearMap.id from map_fin_zero _] at h2
    refine LinearMap.ext fun y => ?_
    have hx := LinearMap.congr_fun h2 y
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
      map_smul] at hx
    rw [LinearMap.zero_apply]
    have : (2 : ℚ) • f' y - f' y = f' y := by rw [two_smul, add_sub_cancel_right]
    rw [← this, hx, sub_self]
  have hid := hneg (e0.trans e1.symm).toLinearMap (hbot _)
  rw [hf'0, sub_zero] at hid
  have hcomp : (e0.trans e1.symm).toLinearMap ∘ₗ f = LinearMap.id := by
    exact LinearMap.ext fun x => by simp [f]
  rw [hcomp] at hid
  have : Module.Finite ℚ (⨂[ℚ]^1 ℚ) := Module.Finite.equiv e1.symm
  rw [LinearMap.trace_id, e1.finrank_eq] at hid
  simp at hid

private theorem tensorPower_subsingleton [Subsingleton V] {m : ℕ} (hm : 0 < m) :
    Subsingleton (⨂[k]^m V) := by
  have h : ∀ x : ⨂[k]^m V, x = 0 := by
    intro x
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      rw [MultilinearMap.map_coord_zero (PiTensorProduct.tprod k) ⟨0, hm⟩
        (Subsingleton.elim _ _), smul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  exact ⟨fun a b => by rw [h a, h b]⟩

/-- Positive instance (the case `V = 0`): every subgroup of `GL(V)` is its own reductive envelope.
The only nonzero maps between tensor powers are the endomorphisms of `V^{⊗0} = k`, and a nonzero
scalar has nonzero trace. -/
theorem isReductiveEnvelope_of_subsingleton [Subsingleton V]
    (G : Subgroup (LinearMap.GeneralLinearGroup k V)) : G.IsReductiveEnvelope G := by
  refine ⟨le_rfl, fun g _ => ?_, fun m n f _ hneg => ?_, fun m n f _ => ?_⟩
  · have : g = 1 := Units.ext (LinearMap.ext fun _ => Subsingleton.elim _ _)
    exact this ▸ G.one_mem
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · have htr := hneg.2 LinearMap.id (fun g _ => by rfl)
        rw [LinearMap.id_comp] at htr
        set e := PiTensorProduct.isEmptyEquiv (R := k) (s := fun _ : Fin 0 => V) (Fin 0)
        rw [← LinearMap.trace_conj' f e] at htr
        set φ := e.conj f
        have hφ : φ = φ 1 • LinearMap.id := LinearMap.ext_ring (by simp)
        rw [hφ, map_smul, LinearMap.trace_id, Module.finrank_self, smul_eq_mul,
          Nat.cast_one, mul_one] at htr
        have : φ = 0 := by rw [hφ, htr, zero_smul]
        have hf : f = e.symm.conj φ := by simp [φ]
        rw [hf, this, map_zero]
      · have := tensorPower_subsingleton (k := k) (V := V) hm
        refine LinearMap.ext fun x => ?_
        rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
    · have := tensorPower_subsingleton (k := k) (V := V) hn
      exact LinearMap.ext fun _ => Subsingleton.elim _ _
  · refine ⟨f, ‹_›, ?_, fun h _ => ?_⟩
    · intro g _
      simp
    · simp

end Envelope

section Line

variable {k W : Type*} [Field k] [AddCommGroup W] [Module k W]

/-- An automorphism that is a scalar acts on a tensor power by the power of the scalar. -/
theorem tensorAct_eq_of_smul (g : LinearMap.GeneralLinearGroup k W) (c : k)
    (hg : (g : W →ₗ[k] W) = c • LinearMap.id) (m : ℕ) :
    tensorAct g m = c ^ m • LinearMap.id := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp only [tensorAct, LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, hg,
    LinearMap.smul_apply, LinearMap.id_coe, id_eq]
  rw [MultilinearMap.map_smul_univ (PiTensorProduct.tprod k) (fun _ => c) x]
  simp

/-- The trace pairing is perfect: a map `f` with `tr(h ∘ f) = 0` for all `h` is zero. -/
theorem eq_zero_of_trace {W₁ W₂ : Type*} [AddCommGroup W₁] [Module k W₁] [Module.Finite k W₁]
    [AddCommGroup W₂] [Module k W₂] (f : W₁ →ₗ[k] W₂)
    (h : ∀ h : W₂ →ₗ[k] W₁, LinearMap.trace k W₁ (h ∘ₗ f) = 0) : f = 0 := by
  by_contra hf
  obtain ⟨w, hw⟩ : ∃ w, f w ≠ 0 := by
    by_contra! H; exact hf (LinearMap.ext H)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hw
  have hc : φ.smulRight w ∘ₗ f = (φ ∘ₗ f).smulRight w := by ext; simp
  simpa [hc, hφ] using h (φ.smulRight w)

/-- Reductive envelopes on a line: every automorphism is a scalar `s g`, and the equivariant maps
between tensor powers are decided by the coincidences `s g ^ m = s g ^ n`. -/
theorem isReductiveEnvelope_line [Module.Finite k W] [Nontrivial W]
    (s : LinearMap.GeneralLinearGroup k W → k)
    (hs : ∀ g : LinearMap.GeneralLinearGroup k W, (g : W →ₗ[k] W) = s g • LinearMap.id)
    (G H : Subgroup (LinearMap.GeneralLinearGroup k W)) (hGH : G ≤ H)
    (h1 : ∀ m n : ℕ, (∀ g ∈ G, s g ^ m = s g ^ n) → ∀ g ∈ H, s g ^ m = s g ^ n)
    (h2 : ∀ g, (∀ m n : ℕ, (∀ h ∈ H, s h ^ m = s h ^ n) → s g ^ m = s g ^ n) → g ∈ H) :
    G.IsReductiveEnvelope H := by
  have hcomm (g) {m n : ℕ} (f : ⨂[k]^m W →ₗ[k] ⨂[k]^n W) :
      f ∘ₗ tensorAct g m = tensorAct g n ∘ₗ f ↔ s g ^ m • f = s g ^ n • f := by
    rw [tensorAct_eq_of_smul g _ (hs g), tensorAct_eq_of_smul g _ (hs g), LinearMap.comp_smul,
      LinearMap.smul_comp, LinearMap.comp_id, LinearMap.id_comp]
  have hsmul {m n : ℕ} {f : ⨂[k]^m W →ₗ[k] ⨂[k]^n W} (hf : f ≠ 0) (a b : k) :
      a • f = b • f ↔ a = b := ⟨fun h => smul_left_injective k hf h, fun h => by rw [h]⟩
  have hequiv (K : Subgroup (LinearMap.GeneralLinearGroup k W)) {m n : ℕ}
      {f : ⨂[k]^m W →ₗ[k] ⨂[k]^n W} (hf : f ≠ 0) :
      IsEquivariant K f ↔ ∀ g ∈ K, s g ^ m = s g ^ n :=
    forall₂_congr fun g _ => (hcomm g f).trans (hsmul hf _ _)
  have hzero (K : Subgroup (LinearMap.GeneralLinearGroup k W)) {m n : ℕ} :
      IsEquivariant K (0 : ⨂[k]^m W →ₗ[k] ⨂[k]^n W) := fun g _ => by simp
  refine ⟨hGH, fun g hg => h2 g fun m n hmn => ?_, fun m n f hf hneg => ?_, fun m n f hf =>
    ⟨f, ?_, by rw [sub_self]; exact ⟨hzero G, fun h _ => by simp⟩⟩⟩
  · obtain ⟨w, hw⟩ := exists_ne (0 : W)
    obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one k hw
    have hne (j : ℕ) : PiTensorProduct.lift
        ((MultilinearMap.mkPiAlgebra k (Fin j) k).compLinearMap fun _ => ℓ)
        (PiTensorProduct.tprod k fun _ => w) = 1 := by
      simp [hℓ, MultilinearMap.mkPiAlgebra_apply]
    let f : ⨂[k]^m W →ₗ[k] ⨂[k]^n W := (PiTensorProduct.lift
      ((MultilinearMap.mkPiAlgebra k (Fin m) k).compLinearMap fun _ => ℓ)).smulRight
        (PiTensorProduct.tprod k fun _ => w)
    have hf : f ≠ 0 := fun h0 => by
      have h3 := LinearMap.congr_fun h0 (PiTensorProduct.tprod k fun _ => w)
      rw [LinearMap.smulRight_apply, hne, one_smul, LinearMap.zero_apply] at h3
      have h4 := hne n
      rw [h3, map_zero] at h4
      exact zero_ne_one h4
    exact (hsmul hf _ _).1 ((hcomm g f).1 (hg m n f ((hequiv H hf).2 hmn)))
  · by_contra hf0
    refine hf0 (eq_zero_of_trace f fun h => hneg.2 h ?_)
    by_cases h0 : h = 0
    · rw [h0]; exact hzero G
    · exact (hequiv G h0).2 fun g hg => ((hequiv H hf0).1 hf g (hGH hg)).symm
  · by_cases hf0 : f = 0
    · rw [hf0]; exact hzero H
    · exact (hequiv H hf0).2 (h1 m n ((hequiv G hf0).1 hf))

end Line

section Principal

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]

/-- An abelian Lie algebra has no principal pair (it is not simple). -/
theorem not_isPrincipalPair_of_isLieAbelian [IsLieAbelian L] (K : LieSubalgebra k L) :
    ¬ K.IsPrincipalPair := by
  rintro ⟨hs, -, -⟩
  exact hs.non_abelian inferInstance

/-- In a finite-dimensional simple Lie algebra the zero subalgebra is not principal: `0` is
nilpotent but not regular. -/
theorem not_isPrincipalPair_bot [FiniteDimensional k L] :
    ¬ (⊥ : LieSubalgebra k L).IsPrincipalPair := by
  rintro ⟨hs, -, x, hx, -, hreg⟩
  rw [LieSubalgebra.mem_bot] at hx
  subst hx
  apply hs.non_abelian
  refine ⟨fun y z => ?_⟩
  have hle := hreg y
  rw [map_zero, LinearMap.ker_zero, finrank_top] at hle
  have htop : (LieAlgebra.ad k L y).ker = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hle)
  have hz : z ∈ (LieAlgebra.ad k L y).ker := htop ▸ Submodule.mem_top
  simpa [LieAlgebra.ad_apply] using hz

/-- A subalgebra contained in the line `k·x`, with `x ∈ K`, `ad x` nilpotent and nonzero, is not
principal: it is not reductive in `𝔤` (the G_a-type subalgebra). -/
theorem not_isPrincipalPair_of_le_line (K : LieSubalgebra k L) (x : L) (hxK : x ∈ K)
    (hline : ∀ y ∈ K, ∃ c : k, y = c • x) (hnil : IsNilpotent (LieAlgebra.ad k L x))
    (hne : LieAlgebra.ad k L x ≠ 0) : ¬ K.IsPrincipalPair := by
  rintro ⟨-, hcompl, -⟩
  let W : LieSubmodule k K L :=
    { toSubmodule := (LieAlgebra.ad k L x).ker
      lie_mem := by
        intro y m hm
        obtain ⟨c, hc⟩ := hline y y.2
        have hm' : ⁅x, m⁆ = 0 := hm
        show ⁅x, ⁅(y : L), m⁆⁆ = 0
        rw [hc, smul_lie, hm', smul_zero, lie_zero] }
  obtain ⟨W', hW⟩ := exists_isCompl W
  have hstable : ∀ w ∈ W', ⁅x, w⁆ ∈ W' := by
    intro w hw
    have := W'.lie_mem (x := (⟨x, hxK⟩ : K)) hw
    rw [LieSubalgebra.coe_bracket_of_module] at this
    exact this
  have hinter : ∀ w ∈ W', ⁅x, w⁆ = 0 → w = 0 := by
    intro w hw h0
    have hW0 : w ∈ W := h0
    have hmem : w ∈ W ⊓ W' := by
      simp only [LieSubmodule.mem_inf]
      exact ⟨hW0, hw⟩
    rwa [hW.inf_eq_bot, LieSubmodule.mem_bot] at hmem
  obtain ⟨n, hn⟩ := hnil
  have hpow : ∀ j : ℕ, ∀ w ∈ W', (LieAlgebra.ad k L x ^ j) w = 0 → w = 0 := by
    intro j
    induction j with
    | zero => intro w _ h; simpa using h
    | succ j ih =>
      intro w hw h
      rw [pow_succ, Module.End.mul_apply, LieAlgebra.ad_apply] at h
      exact hinter w hw (ih _ (hstable w hw) h)
  have hbot : W' = ⊥ := eq_bot_iff.2 fun w hw =>
    (LieSubmodule.mem_bot w).2 (hpow n w hw (by rw [hn]; rfl))
  have htop : W = ⊤ := by simpa [hbot] using hW.sup_eq_top
  apply hne
  ext m
  have : m ∈ W := by rw [htop]; exact LieSubmodule.mem_top m
  exact this

end Principal

section Reduction

open ReductionModP ComplementaryLemmas

/-- The transvection `[[1,1],[0,1]]` in `GL_2(F_5)`. -/
def transvection : Matrix.GeneralLinearGroup (Fin 2) (ZMod 5) :=
  ⟨!![1, 1; 0, 1], !![1, -1; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- The transvection `[[1,1],[0,1]]` lies in the reduction mod 5 of `U_2`. -/
theorem transvection_mem_reduction :
    transvection ∈
      pointsSubgroup (ReductiveEnvelope.unipotentEquations ℤ) (Int.castRingHom (ZMod 5)) := by
  apply Subgroup.subset_closure
  rw [Set.mem_ofPred_eq]
  intro f hf
  simp only [ReductiveEnvelope.unipotentEquations, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl <;> simp [transvection]

/-- With no equations, the reduction is all of `GL_n(F)`. -/
theorem pointsSubgroup_empty {R F : Type*} [CommRing R] [CommRing F] (n : ℕ) (ψ : R →+* F) :
    ReductionModP.pointsSubgroup (n := n) ∅ ψ = ⊤ := by
  rw [ReductionModP.pointsSubgroup, eq_top_iff]
  intro g _
  exact Subgroup.subset_closure (by simp)

/-- Solutions are carried to solutions by ring homomorphisms. -/
theorem eval_map {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] {n : ℕ} (φ : R →+* A)
    (ι : A →+* B) (g : GL (Fin n) A) (f : MvPolynomial (Fin n × Fin n) R) :
    MvPolynomial.eval₂ (ι.comp φ)
      (fun ij => (Matrix.GeneralLinearGroup.map ι g : Matrix _ _ B) ij.1 ij.2) f =
        ι (MvPolynomial.eval₂ φ (fun ij => (g : Matrix _ _ A) ij.1 ij.2) f) :=
  (MvPolynomial.eval₂_comp_left ι φ _ f).symm

/-- Over every universe, what solutions generate consists of solutions: everything happens in a
subalgebra that has a copy in the small universe. -/
theorem eval_eq_zero_of_mem_closure {R : Type u} [CommRing R] {n : ℕ}
    {eqns : Set (MvPolynomial (Fin n × Fin n) R)} (h : DefinesSubgroup eqns) {A : Type w}
    [CommRing A] (φ : R →+* A) {m : ℕ} (s : Fin m → GL (Fin n) A)
    (hs : ∀ i, ∀ f ∈ eqns, MvPolynomial.eval₂ φ (fun ij => (s i : Matrix _ _ A) ij.1 ij.2) f = 0)
    (g : GL (Fin n) A) (hg : g ∈ Subgroup.closure (Set.range s)) :
    ∀ f ∈ eqns, MvPolynomial.eval₂ φ (fun ij => (g : Matrix _ _ A) ij.1 ij.2) f = 0 := by
  let ev : MvPolynomial ((Fin m × Bool) × Fin n × Fin n) R →+* A := MvPolynomial.eval₂Hom φ
    fun i => cond i.1.2 (s i.1.1 : Matrix _ _ A) (↑(s i.1.1)⁻¹ : Matrix _ _ A) i.2.1 i.2.2
  have : Small.{u} ev.range := small_of_surjective ev.rangeRestrict_surjective
  let e : Shrink.{u} ev.range ≃+* ev.range := Shrink.ringEquiv ev.range
  let ι : Shrink.{u} ev.range →+* A := ev.range.subtype.comp e.toRingHom
  have hι : Function.Injective ι := Subtype.val_injective.comp e.injective
  let φ' : R →+* Shrink.{u} ev.range :=
    e.symm.toRingHom.comp (ev.rangeRestrict.comp MvPolynomial.C)
  have hφ : ι.comp φ' = φ := by
    ext r
    simp [ι, φ', ev]
  have hlift (i : Fin m) : ∃ x : GL (Fin n) (Shrink.{u} ev.range),
      Matrix.GeneralLinearGroup.map ι x = s i := by
    have hz (b : Bool) (a c : Fin n) : ∃ z, ι z =
        cond b (s i : Matrix _ _ A) (↑(s i)⁻¹ : Matrix _ _ A) a c :=
      ⟨e.symm (ev.rangeRestrict (MvPolynomial.X ((i, b), a, c))), by simp [ι, ev]⟩
    choose M hM using hz true
    choose N hN using hz false
    have hM' : (Matrix.of M).map ι = (s i : Matrix _ _ A) := by ext a c; exact hM a c
    have hN' : (Matrix.of N).map ι = (↑(s i)⁻¹ : Matrix _ _ A) := by ext a c; exact hN a c
    have hinj : Function.Injective fun X : Matrix (Fin n) (Fin n) _ => X.map ι :=
      Matrix.map_injective hι
    have h1 : Matrix.of M * Matrix.of N = 1 := hinj (by
      simp only [Matrix.map_mul, hM', hN', Matrix.map_one ι (map_zero ι) (map_one ι)]
      exact (s i).mul_inv)
    have h2 : Matrix.of N * Matrix.of M = 1 := hinj (by
      simp only [Matrix.map_mul, hM', hN', Matrix.map_one ι (map_zero ι) (map_one ι)]
      exact (s i).inv_mul)
    exact ⟨⟨_, _, h1, h2⟩, Units.ext hM'⟩
  choose s' hs' using hlift
  have hgm : Subgroup.closure (Set.range s) =
      (Subgroup.closure (Set.range s')).map (Matrix.GeneralLinearGroup.map ι) := by
    rw [MonoidHom.map_closure, ← Set.range_comp]
    exact congrArg _ (congrArg _ (funext fun i => (hs' i).symm))
  rw [hgm] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  intro f hf
  have hmem : g' ∈ pointsSubgroup eqns φ' := by
    refine (Subgroup.closure_mono ?_) hg'
    rintro _ ⟨i, rfl⟩ f hf
    apply hι
    rw [← eval_map, hφ, hs', map_zero]
    exact hs i f hf
  rw [← hφ, eval_map, h _ φ' g' hmem f hf, map_zero]

/-- The points of a subgroup scheme are the solutions of its equations, over algebras in every
universe. -/
theorem mem_pointsSubgroup_iff {R : Type u} [CommRing R] {n : ℕ}
    {eqns : Set (MvPolynomial (Fin n × Fin n) R)} (h : DefinesSubgroup eqns) {A : Type w}
    [CommRing A] (φ : R →+* A) (g : GL (Fin n) A) : g ∈ pointsSubgroup eqns φ ↔
      ∀ f ∈ eqns, MvPolynomial.eval₂ φ (fun ij => (g : Matrix _ _ A) ij.1 ij.2) f = 0 := by
  refine ⟨fun hg => ?_, fun hg => Subgroup.subset_closure hg⟩
  unfold pointsSubgroup at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact eval_eq_zero_of_mem_closure h φ ![] (fun i => i.elim0) 1 (one_mem _)
  | mul x y _ _ hx hy =>
    exact eval_eq_zero_of_mem_closure h φ ![x, y] (Fin.forall_fin_two.2 ⟨hx, hy⟩) _
      (mul_mem (Subgroup.subset_closure ⟨0, rfl⟩) (Subgroup.subset_closure ⟨1, rfl⟩))
  | inv x _ hx =>
    exact eval_eq_zero_of_mem_closure h φ ![x] (Fin.forall_fin_one.2 hx) _
      (inv_mem (Subgroup.subset_closure ⟨0, rfl⟩))

/-- A set of equations defines a subgroup scheme if its solutions over every algebra are the
elements of a subgroup. -/
theorem definesSubgroup_of {R : Type u} [CommRing R] {n : ℕ}
    {eqns : Set (MvPolynomial (Fin n × Fin n) R)}
    (h : ∀ (A : Type u) [CommRing A] (φ : R →+* A), ∃ T : Subgroup (GL (Fin n) A), ∀ g, g ∈ T ↔
      ∀ f ∈ eqns, MvPolynomial.eval₂ φ (fun ij => (g : Matrix _ _ A) ij.1 ij.2) f = 0) :
    DefinesSubgroup eqns := fun A _ φ g hg => by
  obtain ⟨T, hT⟩ := h A φ
  exact (hT g).1 ((Subgroup.closure_le T).2 (fun x hx => (hT x).2 hx) hg)

/-- The equation `x₀₀² = 1` of `μ₂ ⊆ GL_1`. -/
noncomputable def eqnMu2 (R : Type u) [CommRing R] : Set (MvPolynomial (Fin 1 × Fin 1) R) :=
  {MvPolynomial.X (0, 0) ^ 2 - 1}

/-- The group `μ₂(A)` in `GL_1(A)`. -/
def mu2 (A : Type*) [CommRing A] : Subgroup (GL (Fin 1) A) :=
  ((powMonoidHom 2).comp Matrix.GeneralLinearGroup.det).ker

theorem mem_mu2_iff {R A : Type*} [CommRing R] [CommRing A] (φ : R →+* A) (g : GL (Fin 1) A) :
    g ∈ mu2 A ↔ ∀ f ∈ eqnMu2 R,
      MvPolynomial.eval₂ φ (fun ij => (g : Matrix _ _ A) ij.1 ij.2) f = 0 := by
  simp [mu2, eqnMu2, MonoidHom.mem_ker, Units.ext_iff, sub_eq_zero, MvPolynomial.eval₂_sub,
    MvPolynomial.eval₂_pow]

theorem definesSubgroup_mu2 (R : Type u) [CommRing R] : DefinesSubgroup (eqnMu2 R) :=
  definesSubgroup_of fun A _ φ => ⟨mu2 A, mem_mu2_iff φ⟩

section Field

variable {k : Type u} [Field k]

/-- The scalar by which an automorphism of `k^1` acts. -/
def scal (g : LinearMap.GeneralLinearGroup k (Fin 1 → k)) : k :=
  (g : (Fin 1 → k) →ₗ[k] (Fin 1 → k)) (fun _ => 1) 0

theorem coe_eq_smul (g : LinearMap.GeneralLinearGroup k (Fin 1 → k)) :
    (g : (Fin 1 → k) →ₗ[k] (Fin 1 → k)) = scal g • LinearMap.id := by
  refine LinearMap.ext fun v => funext fun i => ?_
  have hv : v = v 0 • (fun _ : Fin 1 => (1 : k)) := by
    funext j; fin_cases j; simp
  rw [Subsingleton.elim i 0, hv]
  simp [scal, mul_comm]

theorem scal_toLin (g : GL (Fin 1) k) :
    scal (Matrix.GeneralLinearGroup.toLin g) = (g : Matrix (Fin 1) (Fin 1) k) 0 0 := by
  simp [scal, Matrix.mulVec, dotProduct]

/-- The subring `ℤ` of a field is finitely generated. -/
theorem finiteType_bot : Algebra.FiniteType ℤ (⊥ : Subring k) :=
  Algebra.FiniteType.of_surjective (Algebra.ofId ℤ (⊥ : Subring k)) fun x => by
    obtain ⟨z, hz⟩ := Subring.mem_bot.1 x.2
    exact ⟨z, Subtype.ext (by simpa using hz)⟩

theorem mem_map_mu2_iff (R : Subring k) (g : LinearMap.GeneralLinearGroup k (Fin 1 → k)) :
    g ∈ (pointsSubgroup (eqnMu2 R) R.subtype).map Matrix.GeneralLinearGroup.toLin.toMonoidHom ↔
      scal g ^ 2 = 1 := by
  obtain ⟨g, rfl⟩ := Matrix.GeneralLinearGroup.toLin.surjective g
  rw [scal_toLin]
  refine (Subgroup.mem_map_iff_mem Matrix.GeneralLinearGroup.toLin.injective).trans ?_
  rw [mem_pointsSubgroup_iff (definesSubgroup_mu2 R)]
  simp [eqnMu2, sub_eq_zero, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_pow]

variable [IsAlgClosed k] [CharZero k]

/-- The data for the finite group `μ₂ = {±1} ⊆ GL_1` over `ℤ`: a finite group is reductive in
characteristic zero, and its own reductive envelope. -/
noncomputable def setupMu2 : Setup k 1 where
  R := ⊥
  finiteType := finiteType_bot
  eqnH := eqnMu2 _
  eqnHV := eqnMu2 _
  definesSubgroupH := definesSubgroup_mu2 _
  definesSubgroupHV := definesSubgroup_mu2 _
  le _ _ _ := le_rfl
  isEnvelope := isReductiveEnvelope_line scal coe_eq_smul _ _ le_rfl (fun _ _ h => h) fun g hg => by
    rw [mem_map_mu2_iff]
    simpa using hg 2 0 fun h hh => by rw [(mem_map_mu2_iff _ h).1 hh, pow_zero]

/-- The data for the group `U_2 ⊆ GL_2` of the upper unitriangular matrices over `ℤ`, that is the
additive group in its representation on the plane: the reductive envelope is `SL_2`. -/
noncomputable def setupUnipotent : Setup k 2 where
  R := ⊥
  finiteType := finiteType_bot
  eqnH := ReductiveEnvelope.unipotentEquations _
  eqnHV := ReductiveEnvelope.specialLinearEquations _
  definesSubgroupH := definesSubgroup_of fun _ _ φ => ⟨_, ReductiveEnvelope.mem_unipotent_iff φ⟩
  definesSubgroupHV := definesSubgroup_of fun _ _ φ => ⟨_, ReductiveEnvelope.mem_ker_det_iff φ⟩
  le A _ φ := by
    rw [ReductiveEnvelope.pointsSubgroup_unipotentEquations,
      ReductiveEnvelope.pointsSubgroup_specialLinearEquations]
    exact ReductiveEnvelope.unipotent_le_ker_det A
  isEnvelope := by
    rw [ReductiveEnvelope.pointsSubgroup_unipotentEquations,
      ReductiveEnvelope.pointsSubgroup_specialLinearEquations]
    exact ReductiveEnvelope.isReductiveEnvelope_specialLinear k

/-- For `U_2` over `ℤ` the finite group `H(F_q)` has `p` elements, since `q = p`. -/
theorem card_pointsSubgroup_unipotent (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (ψ : (setupUnipotent (k := k)).R →+* K) :
    Nat.card (pointsSubgroup (setupUnipotent (k := k)).eqnH ψ.rangeRestrict) = p := by
  have h1 : pointsSubgroup (setupUnipotent (k := k)).eqnH ψ.rangeRestrict =
      ReductiveEnvelope.unipotent ψ.range :=
    ReductiveEnvelope.pointsSubgroup_unipotentEquations _
  have h2 : ψ.range = (ZMod.castHom (dvd_refl p) K).range := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨z, hz⟩ := Subring.mem_bot.1 y.2
      refine ⟨z, ?_⟩
      rw [map_intCast, ← map_intCast ψ]
      exact congrArg ψ (Subtype.ext (by simpa using hz))
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := ZMod.intCast_surjective y
      exact ⟨z, by simp⟩
  have h3 : Nat.card ψ.range = p := by
    rw [h2]
    exact (Nat.card_congr (Equiv.ofInjective _ (ZMod.castHom_injective K)).symm).trans
      (Nat.card_zmod p)
  rw [h1, ← h3]
  exact (Nat.card_congr (Equiv.ofInjective _
    (Matrix.GeneralLinearGroup.injective_upperRightHom (R := ψ.range)))).symm

/-- The equation `x₀₀ = 2` belongs to no data: its solution over `k` generates the powers of `2`,
which are no solutions. -/
theorem setup_eqnH_ne (S : Setup k 1) : S.eqnH ≠ {MvPolynomial.X (0, 0) - 2} := by
  intro h
  let g : GL (Fin 1) k := Matrix.GeneralLinearGroup.scalar (Fin 1) (Units.mk0 2 two_ne_zero)
  have hg : g ∈ pointsSubgroup S.eqnH S.R.subtype := Subgroup.subset_closure (by
    rw [h]; rintro f rfl; simp [g, MvPolynomial.eval₂_sub])
  have h4 := S.definesSubgroupH k S.R.subtype (g * g) (mul_mem hg hg) (MvPolynomial.X (0, 0) - 2)
    (by rw [h]; rfl)
  have h2 : (2 : k) * 2 - 2 = 0 := by simpa [g, MvPolynomial.eval₂_sub] using h4
  norm_num at h2

end Field

/-- `H(F_q)` acts on the object `V_ψ = K^n` of `C` by matrix multiplication on column vectors,
through `GL_n(F_q) → GL_n(K)`. -/
theorem reduction_ρ_apply {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
    (S : Setup k n) (K : Type*) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
    [Algebra (ZMod p) K] [Algebra.IsAlgebraic (ZMod p) K] (ψ : S.R →+* K)
    (g : ReductionModP.pointsSubgroup S.eqnH ψ.rangeRestrict) (v : Fin n → K) :
    (S.reduction K p ψ).ρ g v =
      Matrix.mulVec (((g : GL (Fin n) ψ.range) : Matrix (Fin n) (Fin n) ψ.range).map (↑)) v :=
  rfl

/-- `V_ψ = V(F̄_p)` has dimension `n` over the coefficient field `K = F̄_p` (not `n · [F_q : F_p]`,
as `F_q^n` over `F_p` would). -/
theorem finrank_reduction {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
    (S : Setup k n) (K : Type*) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
    [Algebra (ZMod p) K] [Algebra.IsAlgebraic (ZMod p) K] (ψ : S.R →+* K) :
    Module.finrank K (S.reduction K p ψ) = n :=
  Module.finrank_fin_fun K

/-- For `K` algebraic over `F_p` (EO's `F̄_p`), the image `ψ(R)` of the finitely generated ring
`R` is finite: it lies in the `F_p`-subalgebra generated by the images of finitely many ring
generators, which is a finite-dimensional `F_p`-vector space. -/
theorem finite_range {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
    (S : Setup k n) (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    [Algebra.IsAlgebraic (ZMod p) K] (ψ : S.R →+* K) : Finite ψ.range := by
  have := S.finiteType
  obtain ⟨s, hs⟩ := this.out
  set A := Algebra.adjoin (ZMod p) (ψ '' (s : Set S.R))
  have hA : Module.Finite (ZMod p) A :=
    (Module.Finite.iff_fg (N := Subalgebra.toSubmodule A)).2 <| fg_adjoin_of_finite
      ((s.finite_toSet).image ψ)
      fun x _ => (isAlgebraic_iff_isIntegral (K := ZMod p)).1 (Algebra.IsAlgebraic.isAlgebraic x)
  have : Finite A := Module.finite_of_finite (ZMod p)
  have hcl : ∀ r : S.R, r ∈ Subring.closure (s : Set S.R) := by
    intro r
    rw [← mem_subalgebraOfSubring, ← Algebra.adjoin_int, hs]
    exact Algebra.mem_top
  have hle : ψ.range ≤ A.toSubring := by
    rintro _ ⟨r, rfl⟩
    have hr : ψ r ∈ (Subring.closure (s : Set S.R)).map ψ := Subring.mem_map.2 ⟨r, hcl r, rfl⟩
    rw [RingHom.map_closure] at hr
    exact Subring.closure_le.2 (fun x hx => Algebra.subset_adjoin hx) hr
  exact Set.Finite.to_subtype ((Set.toFinite (A : Set K)).subset hle)

/-- For `K = F̄_p` (algebraic over `F_p`), the group `H(F_q)` of points of `H` in `F_q = ψ(R)`,
whose representations form `C = S.category K p ψ`, is a finite group. -/
theorem finite_pointsSubgroup {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
    (S : Setup k n) (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    [Algebra.IsAlgebraic (ZMod p) K] (ψ : S.R →+* K) :
    Finite (ReductionModP.pointsSubgroup S.eqnH ψ.rangeRestrict) := by
  have := finite_range S K p ψ
  infer_instance

end Reduction

section BasedRings

open Polynomial BasedRing

private theorem b2 : KInfty.basisElt 2 = X ^ 2 - X - 1 := by
  rw [show KInfty.basisElt 2 = (X - 1) * X - 1 from rfl]; ring

private theorem b3 : KInfty.basisElt 3 = X ^ 3 - 2 * X ^ 2 - X + 1 := by
  rw [show KInfty.basisElt 3 = (X - 1) * KInfty.basisElt 2 - X from rfl, b2]; ring

private theorem b4 : KInfty.basisElt 4 = X ^ 4 - 3 * X ^ 3 + 3 * X := by
  rw [show KInfty.basisElt 4 = (X - 1) * KInfty.basisElt 3 - KInfty.basisElt 2 from rfl, b3, b2]
  ring

/-- Test (dimension): evaluation at `3` (the dimension of `X_1`, the 3-dimensional
representation of `SO(3)`) sends `X_i` to `2i + 1`. -/
theorem kInfty_eval_three (i : ℕ) : (KInfty.basisElt i).eval 3 = 2 * (i : ℤ) + 1 := by
  have h : ∀ i : ℕ, (KInfty.basisElt i).eval 3 = 2 * (i : ℤ) + 1 ∧
      (KInfty.basisElt (i + 1)).eval 3 = 2 * ((i : ℤ) + 1) + 1 := by
    intro i
    induction i with
    | zero => exact ⟨by simp [show KInfty.basisElt 0 = 1 from rfl],
        by norm_num [show KInfty.basisElt 1 = X from rfl]⟩
    | succ j ih =>
      refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩
      rw [show KInfty.basisElt (j + 1 + 1) =
          (X - 1) * KInfty.basisElt (j + 1) - KInfty.basisElt j from rfl]
      simp only [eval_sub, eval_mul, eval_X, eval_one, ih.1, ih.2]
      push_cast; ring
  exact (h i).1

/-- Test (Clebsch–Gordan for `SO(3)`): `X_2 X_2 = X_0 + X_1 + X_2 + X_3 + X_4` in `K∞`. -/
theorem kInfty_two_mul_two : KInfty.basisElt 2 * KInfty.basisElt 2 =
    KInfty.basisElt 0 + KInfty.basisElt 1 + KInfty.basisElt 2 + KInfty.basisElt 3 +
      KInfty.basisElt 4 := by
  rw [b4, b3, b2, show KInfty.basisElt 0 = 1 from rfl, show KInfty.basisElt 1 = X from rfl]
  ring

/-- In `K_2`, `X_1² = 1 + X_1 + X_2` and `X_1 X_2 = X_1`. -/
theorem k_two_test :
    K.basisElt 2 1 * K.basisElt 2 1 = K.basisElt 2 0 + K.basisElt 2 1 + K.basisElt 2 2 ∧
      K.basisElt 2 1 * K.basisElt 2 2 = K.basisElt 2 1 := by
  show Ideal.Quotient.mk _ (KInfty.basisElt 1) * Ideal.Quotient.mk _ (KInfty.basisElt 1) =
      Ideal.Quotient.mk _ (KInfty.basisElt 0) + Ideal.Quotient.mk _ (KInfty.basisElt 1) +
        Ideal.Quotient.mk _ (KInfty.basisElt 2) ∧
    Ideal.Quotient.mk _ (KInfty.basisElt 1) * Ideal.Quotient.mk _ (KInfty.basisElt 2) =
      Ideal.Quotient.mk _ (KInfty.basisElt 1)
  simp only [← map_mul, ← map_add, Ideal.Quotient.eq, Ideal.mem_span_singleton, Nat.reduceAdd,
    b3, b2, show KInfty.basisElt 0 = 1 from rfl, show KInfty.basisElt 1 = X from rfl]
  exact ⟨⟨0, by ring⟩, ⟨1, by ring⟩⟩

/-- In `K_2`, `X_2² = X_0` (the sign representation of `S_3` squares to the unit). -/
theorem k_two_sq_two : K.basisElt 2 2 * K.basisElt 2 2 = K.basisElt 2 0 := by
  show Ideal.Quotient.mk _ (KInfty.basisElt 2) * Ideal.Quotient.mk _ (KInfty.basisElt 2) =
    Ideal.Quotient.mk _ (KInfty.basisElt 0)
  simp only [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton, Nat.reduceAdd, b3, b2,
    show KInfty.basisElt 0 = 1 from rfl]
  exact ⟨X - 1, by ring⟩

/-- The dimension homomorphism `K_2 → ℤ` with `X_1 ↦ 2` (`K_2 ≅ K_0(Rep S_3)`) sends
`(X_0, X_1, X_2)` to `(1, 2, 1)`; in particular `X_2 ≠ 0` in `K_2`. -/
theorem k_two_dim : ∃ φ : K 2 →+* ℤ,
    φ (K.basisElt 2 0) = 1 ∧ φ (K.basisElt 2 1) = 2 ∧ φ (K.basisElt 2 2) = 1 := by
  refine ⟨Ideal.Quotient.lift _ (Polynomial.evalRingHom 2) ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 ha
    norm_num [b3, b2]
  · show (Ideal.Quotient.lift _ _ _) (Ideal.Quotient.mk _ (KInfty.basisElt 0)) = 1
    rw [Ideal.Quotient.lift_mk, show KInfty.basisElt 0 = 1 from rfl]
    simp
  · show (Ideal.Quotient.lift _ _ _) (Ideal.Quotient.mk _ (KInfty.basisElt 1)) = 2
    rw [Ideal.Quotient.lift_mk, show KInfty.basisElt 1 = X from rfl]
    simp
  · show (Ideal.Quotient.lift _ _ _) (Ideal.Quotient.mk _ (KInfty.basisElt 2)) = 1
    rw [Ideal.Quotient.lift_mk, b2]
    simp

/-- In `K_l` (`l ≥ 1`), the truncation rule `X_1 X_l = X_{l-1}`. -/
theorem k_one_mul_last (l : ℕ) (hl : 1 ≤ l) :
    K.basisElt l ⟨1, by omega⟩ * K.basisElt l (Fin.last l) = K.basisElt l ⟨l - 1, by omega⟩ := by
  obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
  show Ideal.Quotient.mk _ (KInfty.basisElt 1) * Ideal.Quotient.mk _ (KInfty.basisElt (j + 1)) =
    Ideal.Quotient.mk _ (KInfty.basisElt (j + 1 - 1))
  rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton, Nat.add_sub_cancel,
    show KInfty.basisElt (j + 1 + 1) =
      (X - 1) * KInfty.basisElt (j + 1) - KInfty.basisElt j from rfl,
    show KInfty.basisElt 1 = X from rfl]
  exact ⟨1, by ring⟩

/-- In `K̃_l` (`l ≥ 1`), the truncation rule `X_1 X_l = X_{l-1} + X_l`. -/
theorem kTilde_one_mul_last (l : ℕ) (hl : 1 ≤ l) :
    KTilde.basisElt l ⟨1, by omega⟩ * KTilde.basisElt l (Fin.last l) =
      KTilde.basisElt l ⟨l - 1, by omega⟩ + KTilde.basisElt l (Fin.last l) := by
  obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
  show Ideal.Quotient.mk _ (KInfty.basisElt 1) * Ideal.Quotient.mk _ (KInfty.basisElt (j + 1)) =
    Ideal.Quotient.mk _ (KInfty.basisElt (j + 1 - 1)) +
      Ideal.Quotient.mk _ (KInfty.basisElt (j + 1))
  rw [← map_mul, ← map_add, Ideal.Quotient.eq, Ideal.mem_span_singleton, Nat.add_sub_cancel,
    show KInfty.basisElt (j + 1 + 1) =
      (X - 1) * KInfty.basisElt (j + 1) - KInfty.basisElt j from rfl,
    show KInfty.basisElt 1 = X from rfl]
  exact ⟨1, by ring⟩

/-- `K̃_1` is the Fibonacci ring: it has a ring homomorphism to `ℝ` sending `X_1` to the golden
ratio `(1 + √5)/2` (its Frobenius–Perron dimension); in particular `X_1² ≠ X_0`. -/
theorem kTilde_one_golden : ∃ φ : KTilde 1 →+* ℝ,
    φ (KTilde.basisElt 1 1) = (1 + Real.sqrt 5) / 2 := by
  refine ⟨Ideal.Quotient.lift _ (Polynomial.eval₂RingHom (Int.castRingHom ℝ)
    ((1 + Real.sqrt 5) / 2)) ?_, ?_⟩
  · intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 ha
    rw [show 1 + 1 = 2 from rfl, b2]
    have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_one]
    rw [mul_eq_zero]
    left
    linear_combination h5 / 4
  · show (Ideal.Quotient.lift _ _ _) (Ideal.Quotient.mk _ (KInfty.basisElt 1)) = _
    rw [Ideal.Quotient.lift_mk, show KInfty.basisElt 1 = X from rfl]
    simp

end BasedRings

end SemisimplificationSanity
