/-
Tests for the de Rham complex as a commutative dg algebra.
-/
import Canon.Lemmas.DerivedGeometry.EtaleLift.HomologyClass
import Canon.Lemmas.Manifold.DifferentialForm.FunctionForm
import Canon.Manifold.DeRham
import Canon.Manifold.DeRham.Sanity
import Canon.Published3.Manifold.DeRhamAlgebra
import Canon.Supergeometry.PiTangent
import Mathlib.Analysis.Calculus.Deriv.Abs

namespace Published3.DeRhamAlgebraSanity

open scoped Manifold ContDiff DirectSum
open Manifold
open DeRhamForms (of)

set_option maxSynthPendingDepth 3

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {p q : ℕ}

/-- Property: the product of forms of degrees `p` and `q` changes by `(-1) ^ (p q)` when the factors
are exchanged. -/
theorem of_mul_of_comm (α : smoothForms I M p) (β : smoothForms I M q) :
    of I M p α * of I M q β = (-1 : ℝ) ^ (p * q) • (of I M q β * of I M p α) := by
  rw [DeRhamForms.of_mul_of, DeRhamForms.of_mul_of, ← map_smul]
  exact DeRhamForms.of_eq_of (WedgeRing.wedge_comm (a := α) (b := β) rfl rfl)

/-- The value of the wedge product of two alternating maps of one variable. -/
theorem wedgeAt_one_one (a b : E [⋀^Fin 1]→L[ℝ] ℝ) (u v : E) :
    wedgeAt a b ![u, v] = a ![u] * b ![v] - a ![v] * b ![u] := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin (1 + 1)))) = {1, Equiv.swap 0 1} := by decide
  rw [WedgeAlgebra.wedgeAt_apply, WedgeAlgebra.altSum, hu, Finset.sum_pair (by decide)]
  have h : ∀ (c : E [⋀^Fin 1]→L[ℝ] ℝ) (w : Fin 1 → E), c w = c ![w 0] := fun c w =>
    congrArg c (funext fun i => by rw [Subsingleton.elim i 0]; rfl)
  rw [h a, h b, h a (_ ∘ _), h b (_ ∘ _)]
  simp [Fin.castAdd, Fin.natAdd, sub_eq_add_neg]

/-- Value: the product of two one-forms on two vectors is `α u * β v - α v * β u`. -/
theorem mul_oneForms_apply (α β : smoothForms I M 1) (x : M) (u v : TangentSpace I x) :
    ((of I M 1 α * of I M 1 β) 2).1 x ![u, v] =
      α.1 x ![u] * β.1 x ![v] - α.1 x ![v] * β.1 x ![u] := by
  have h : (of I M 1 α * of I M 1 β) 2 = DeRhamForms.wedge I M 1 1 α β :=
    (congrArg (fun η : DeRhamForms I M => η 2) (DeRhamForms.of_mul_of α β)).trans
      (DeRhamForms.of_apply (q := 1 + 1) _)
  rw [h]
  exact wedgeAt_one_one (E := E) (α.1 x) (β.1 x) u v

/-- A smooth function as a form of degree zero. -/
def function (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) : smoothForms I M 0 :=
  ⟨functionForm I f, isSmoothForm_functionForm f.contMDiff⟩

/-- Value: in degree zero the algebra holds the smooth functions with their usual product. -/
theorem exists_algHom_functions :
    ∃ φ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ] DeRhamForms I M, Function.Injective φ ∧
      ∀ f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯, φ f = of I M 0 (function f) := by
  have hmul : ∀ a b : ℝ, ∀ v : Fin (0 + 0) → E, wedgeAt
      (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) a)
      (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) b) v = a * b := fun a b v => by
    rw [WedgeAlgebra.wedgeAt_apply]
    simp [WedgeAlgebra.altSum]
  have hm : ∀ f g : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯,
      of I M 0 (function (f * g)) = of I M 0 (function f) * of I M 0 (function g) := fun f g => by
    rw [DeRhamForms.of_mul_of]
    exact DeRhamForms.of_eq_of (WedgeRing.mk_eq_mk (Nat.zero_add 0).symm
      fun x v => (hmul (f x) (g x) v).symm)
  refine ⟨AlgHom.ofLinearMap (of I M 0 ∘ₗ
    { toFun := function
      map_add' := fun f g => Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => rfl)
      map_smul' := fun c f => Subtype.ext (funext fun x =>
        ContinuousAlternatingMap.ext fun v => rfl) }) rfl hm, fun f g h => ?_, fun _ => rfl⟩
  ext x
  exact congrArg (fun η : smoothForms I M 0 => η.1 x ![]) (DeRhamForms.of_injective h)

/-- Property: the square of a one-form vanishes. -/
theorem of_mul_self (α : smoothForms I M 1) : of I M 1 α * of I M 1 α = 0 := by
  have h := of_mul_of_comm α α
  rw [Nat.mul_one, pow_one, neg_one_smul ℝ (of I M 1 α * of I M 1 α)] at h
  have h2 : (2 : ℝ) • (of I M 1 α * of I M 1 α) = 0 := by
    rw [two_smul ℝ (of I M 1 α * of I M 1 α)]
    exact add_eq_zero_iff_eq_neg.2 h
  exact (smul_eq_zero_iff_right two_ne_zero).1 h2

/-- Example: at a point `x` of the plane the product `dx dy` takes the value `1` on the coordinate
vectors. -/
theorem dx_mul_dy (x : ℝ × ℝ) (dx dy : smoothForms 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 1)
    (hdx : ∀ v : ℝ × ℝ, dx.1 x ![v] = v.1) (hdy : ∀ v : ℝ × ℝ, dy.1 x ![v] = v.2) :
    ((of _ _ 1 dx * of _ _ 1 dy) 2).1 x ![((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))] = 1 := by
  refine (mul_oneForms_apply dx dy x _ _).trans ?_
  rw [hdx, hdy, hdx, hdy]
  norm_num

/-- Example: the plane has these one-forms, so its algebra is not commutative. -/
theorem exists_mul_ne_mul : ∃ a b : DeRhamForms 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ), a * b ≠ b * a := by
  have hs : ∀ L : ℝ × ℝ →L[ℝ] ℝ, IsSmoothForm 𝓘(ℝ, ℝ × ℝ) fun _ : ℝ × ℝ =>
      ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1) L := fun L =>
    (isSmoothForm_self_iff _).2 contDiff_const
  let dx : smoothForms 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 1 := ⟨_, hs (.fst ℝ ℝ ℝ)⟩
  let dy : smoothForms 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 1 := ⟨_, hs (.snd ℝ ℝ ℝ)⟩
  refine ⟨of _ _ 1 dx, of _ _ 1 dy, fun h => ?_⟩
  have h1 := dx_mul_dy 0 dx dy (fun _ => rfl) fun _ => rfl
  rw [h] at h1
  have h2 := (mul_oneForms_apply dy dx 0 ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))).symm.trans h1
  have h3 : (0 : ℝ) * 0 - 1 * 1 = 1 := h2
  norm_num at h3

/-- Non-example: no element has the absolute value as its part of degree zero, since this function
is not smooth. -/
theorem ne_abs (η : DeRhamForms 𝓘(ℝ) ℝ) : ∃ x : ℝ, (η 0).1 x ![] ≠ |x| := by
  by_contra! h
  obtain ⟨g, hg, hx⟩ : ∃ g : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ,
      IsSmoothForm 𝓘(ℝ, ℝ) g ∧ ∀ x : ℝ, g x ![] = |x| := ⟨(η 0).1, (η 0).2, h⟩
  have hf : DifferentiableAt ℝ g 0 :=
    ((isSmoothForm_self_iff _).1 hg).differentiable (by simp) 0
  have hc := DifferentiableAt.comp (0 : ℝ)
    (ContinuousAlternatingMap.apply ℝ ℝ ℝ (![] : Fin 0 → ℝ)).differentiableAt hf
  have hd : DifferentiableAt ℝ (fun x : ℝ => g x ![]) 0 := hc
  have e : (fun x : ℝ => g x ![]) = abs := funext hx
  rw [e] at hd
  exact not_differentiableAt_abs_zero hd

/-- Comparison: on a manifold of finite dimension these are all forms of `Supermanifold.allForms`,
which are given by their parts in all degrees. -/
theorem exists_linearEquiv_allForms [FiniteDimensional ℝ E] :
    ∃ φ : DeRhamForms I M ≃ₗ[ℝ] Supermanifold.allForms I M, ∀ η q, (φ η).1 q = (η q).1 := by
  let φ : DeRhamForms I M →ₗ[ℝ] Supermanifold.allForms I M :=
    { toFun := fun η => ⟨fun q => (η q).1, fun q => (η q).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨LinearEquiv.ofBijective φ ⟨fun η θ h => DFinsupp.ext fun q => Subtype.ext ?_,
    fun θ => ⟨DFinsupp.mk (Finset.range (Module.finrank ℝ E + 1)) fun q => ⟨θ.1 q, θ.2 q⟩,
      Subtype.ext (funext fun q => ?_)⟩⟩, fun _ _ => rfl⟩
  · exact congrFun (congrArg Subtype.val h) q
  · refine (congrArg Subtype.val (DFinsupp.mk_apply (β := fun q => smoothForms I M q))).trans ?_
    split_ifs with hq
    · rfl
    · exact funext fun x => (ContinuousAlternatingMap.eq_zero_of_finrank_lt (E := E)
        (Nat.succ_le_iff.1 (not_lt.1 fun h => hq (Finset.mem_range.2 h))) (θ.1 q x)).symm

/-- The boundaries of the dg algebra are the exact forms. -/
theorem exists_d_eq_iff (η : smoothForms I M q) :
    (∃ θ ∈ DeRhamForms.deg I M (-q + 1), DeRhamForms.d I M θ = of I M q η) ↔
      η.1 ∈ exactForms I M q := by
  constructor
  · rintro ⟨θ, hθ, h⟩
    obtain rfl | ⟨r, θ, hr, rfl⟩ := DeRhamForms.eq_zero_or_of hθ
    · rw [map_zero] at h
      obtain rfl : η = 0 := DeRhamForms.of_injective (h.symm.trans (map_zero _).symm)
      exact zero_mem _
    · obtain rfl : q = r + 1 := by omega
      exact ⟨θ, congrArg Subtype.val (DeRhamForms.of_injective ((DeRhamForms.d_of θ).symm.trans h))⟩
  · intro h
    cases q with
    | zero =>
      obtain rfl : η = 0 := Subtype.ext h
      exact ⟨0, zero_mem _, (map_zero _).trans (map_zero _).symm⟩
    | succ q =>
      obtain ⟨ζ, hζ⟩ := h
      refine ⟨of I M q ζ, ?_, (DeRhamForms.d_of ζ).trans (congrArg _ (Subtype.ext hζ))⟩
      rw [Nat.cast_succ, neg_add, neg_add_cancel_right]
      exact DeRhamForms.of_mem ζ

/-- Comparison: the homology of the dg algebra in degree `-q` is the de Rham cohomology of the
manifold in degree `q`. -/
theorem exists_homologyDeg_equiv (q : ℕ) :
    Nonempty ((deRhamAlgebra I M).obj.homologyDeg (-q) ≃ₗ[ℝ] deRhamCohomology I M q) := by
  have hc : ∀ η : LinearMap.ker (extDerivLinear I M q),
      of I M q η.1 ∈ CommDGAlgCat.homogeneousCycles (deRhamAlgebra I M) (-q) := fun η => by
    have h : DeRhamForms.diff I M q η.1 = 0 := Subtype.ext (LinearMap.mem_ker.1 η.2)
    exact ⟨DeRhamForms.of_mem η.1, (DeRhamForms.d_of η.1).trans ((congrArg _ h).trans (map_zero _))⟩
  let f : LinearMap.ker (extDerivLinear I M q) →ₗ[ℝ] (deRhamAlgebra I M).obj.homologyDeg (-q) :=
    (CommDGAlgCat.homologyClass (deRhamAlgebra I M) (-q) ∘ₗ
      (of I M q ∘ₗ Submodule.subtype _).codRestrict _ hc).codRestrict _ fun η =>
        CommDGAlgCat.homologyClass_mem (-q) _
  have hf : Function.Surjective f := fun c => by
    obtain ⟨⟨z, hz, hz'⟩, hzc⟩ := CommDGAlgCat.toHomologyModule_surjective (-q : ℤ) c
    obtain ⟨η, rfl⟩ : ∃ η : smoothForms I M q, z = of I M q η := by
      obtain rfl | ⟨r, η, hr, rfl⟩ := DeRhamForms.eq_zero_or_of hz
      · exact ⟨0, (map_zero _).symm⟩
      · obtain rfl : q = r := by exact_mod_cast neg_injective hr
        exact ⟨η, rfl⟩
    have hη : DeRhamForms.diff I M q η = 0 := DeRhamForms.of_injective
      ((DeRhamForms.d_of η).symm.trans ((LinearMap.mem_ker.1 hz').trans (map_zero _).symm))
    exact ⟨⟨η, LinearMap.mem_ker.2 (congrArg Subtype.val hη)⟩,
      Subtype.ext (congrArg Subtype.val hzc)⟩
  have hk : LinearMap.ker f = (exactForms I M q).comap ((smoothForms I M q).subtype ∘ₗ
      (LinearMap.ker (extDerivLinear I M q)).subtype) := by
    ext η
    exact LinearMap.mem_ker.trans (Subtype.ext_iff.trans
      ((CommDGAlgCat.homologyClass_eq_zero_iff ⟨_, hc η⟩).trans (exists_d_eq_iff η.1)))
  exact ⟨(f.quotKerEquivOfSurjective hf).symm.trans (Submodule.quotEquivOfEq _ _ hk)⟩

/-- Example: the dg algebra of the circle has homology in degree `-1`, the class of the angular
form. -/
theorem not_subsingleton_circle (n : ℤ) (hn : n = -(1 : ℕ)) :
    ¬ Subsingleton ((deRhamAlgebra (𝓡 1) (FlatTorus 1)).obj.homologyDeg n) := by
  subst hn
  obtain ⟨e⟩ := exists_homologyDeg_equiv (I := 𝓡 1) (M := FlatTorus 1) 1
  exact fun _ => deRhamCohomology.not_subsingleton_one_circle e.symm.toEquiv.subsingleton

/-- Non-example: the dg algebra of the line has no homology in degree `-1`, since every one-form is
exact. -/
theorem subsingleton_line (n : ℤ) (hn : n = -(1 : ℕ)) :
    Subsingleton ((deRhamAlgebra 𝓘(ℝ, ℝ) ℝ).obj.homologyDeg n) := by
  subst hn
  obtain ⟨e⟩ := exists_homologyDeg_equiv (I := 𝓘(ℝ, ℝ)) (M := ℝ) 1
  have := deRhamCohomology.subsingleton_one_real_line
  exact e.toEquiv.subsingleton

/-- Value: the differential of a smooth function is its derivative. -/
theorem d_function {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (df : smoothForms I M 1)
    (h : ∀ (x : M) (v : TangentSpace I x), df.1 x ![v] = mfderiv I 𝓘(ℝ, ℝ) f x v) :
    (deRhamAlgebra I M).obj.d (of I M 0 ⟨_, isSmoothForm_functionForm hf⟩) = of I M 1 df := by
  refine (DeRhamForms.d_of _).trans (congrArg _ (Subtype.ext (funext fun x =>
    ContinuousAlternatingMap.ext fun v => ?_)))
  have hv : v = ![v 0] := funext fun i => by fin_cases i; rfl
  rw [hv]
  exact (differential_apply (hf.mdifferentiable (by simp) x) (v 0)).trans (h x (v 0)).symm

/-- Value: on the line the differential of the coordinate `t` is the one-form `dt`. -/
theorem d_coordinate (t : smoothForms 𝓘(ℝ, ℝ) ℝ 0) (ht : ∀ x : ℝ, t.1 x ![] = x)
    (dt : smoothForms 𝓘(ℝ, ℝ) ℝ 1) (hdt : ∀ x v : ℝ, dt.1 x ![v] = v) :
    (deRhamAlgebra 𝓘(ℝ, ℝ) ℝ).obj.d (of _ _ 0 t) = of _ _ 1 dt := by
  have e : t = ⟨_, isSmoothForm_functionForm (f := fun x : ℝ => x) contMDiff_id⟩ :=
    Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => by
      rw [Subsingleton.elim v ![]]
      exact ht x)
  rw [e]
  refine d_function contMDiff_id dt fun x v => (hdt x v).trans ?_
  rw [mfderiv_id]
  rfl

/-- Property: there are no forms of positive homological degree. -/
theorem deg_eq_bot {n : ℤ} (hn : 0 < n) : (deRhamAlgebra I M).obj.deg n = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun η hη => ?_
  obtain h | ⟨q, θ, hq, -⟩ := DeRhamForms.eq_zero_or_of hη
  · exact h
  · omega

/-- Property: there are no forms above the dimension of the manifold. -/
theorem deg_eq_bot_of_finrank_lt [FiniteDimensional ℝ E] (hq : Module.finrank ℝ E < q) :
    (deRhamAlgebra I M).obj.deg (-q) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun η hη => ?_
  obtain h | ⟨r, θ, hr, rfl⟩ := DeRhamForms.eq_zero_or_of hη
  · exact h
  · obtain rfl : q = r := by exact_mod_cast neg_injective hr
    obtain rfl : θ = 0 := Subtype.ext (funext fun x =>
      ContinuousAlternatingMap.eq_zero_of_finrank_lt (E := E) hq (θ.1 x))
    exact map_zero _

end

end Published3.DeRhamAlgebraSanity
