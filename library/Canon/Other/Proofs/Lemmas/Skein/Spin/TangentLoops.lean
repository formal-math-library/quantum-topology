import Canon.Other.Proofs.Lemmas.Topology.NonzeroVectors
import Canon.Other.Proofs.Skein.SpinStructure
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Homotopy.Lifting

/-!
# Loops of nonzero tangent vectors of a surface

The nonzero tangent vectors of a connected surface form a connected space. Every loop of the
surface is the loop of feet of a loop of vectors, and a sign of loops of vectors which is trivial
on the turn in one fibre comes from a sign of loops of the surface. Hence the spin structures of a
surface are a torsor under the homomorphisms `π₁(F) → {±1}`.
-/

noncomputable section

open scoped Manifold ContDiff Real
open Bundle

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]

namespace NonzeroTangent

theorem pathConnectedSpace [PathConnectedSpace F] (hE : 1 < Module.finrank ℝ E) :
    PathConnectedSpace (NonzeroTangent I F) :=
  have := Manifold.locallyCompact_of_finiteDimensional (M := F) I
  pathConnectedSpace_nonzero (V := E) (E := TangentSpace I) hE

/-- Every loop of the surface is the loop of feet of a loop of vectors. -/
theorem map_proj_surjective (hE : 1 < Module.finrank ℝ E) (v₀ : NonzeroTangent I F) :
    Function.Surjective (FundamentalGroup.map (proj I F) v₀) := fun g => by
  have := Manifold.locallyCompact_of_finiteDimensional (M := F) I
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  obtain ⟨w, P, hw, hP⟩ := exists_lift_path (V := E) (v := v₀) γ
  -- back to the base vector inside the fibre
  set x₀ := v₀.1.proj
  set φ := (trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt ℝ x₀
    (mem_baseSet_trivializationAt E _ x₀)
  obtain ⟨u, hu⟩ : ∃ u : TangentSpace I x₀, w.1 = ⟨x₀, u⟩ := by
    obtain ⟨⟨y, u⟩, h⟩ := w
    obtain rfl : y = x₀ := hw
    exact ⟨u, rfl⟩
  have hu0 : u ≠ 0 := by
    obtain ⟨z, hz⟩ := w
    obtain rfl : z = ⟨x₀, u⟩ := hu
    exact hz
  have hne : ∀ v : TangentSpace I x₀, v ≠ 0 → φ v ∈ ({0}ᶜ : Set E) := fun v hv h =>
    hv (φ.injective (h.trans (map_zero φ).symm))
  have hj := (isPathConnected_compl_singleton_of_one_lt_rank (E := E)
    (Module.lt_rank_of_lt_finrank (n := 1) hE) 0).joinedIn (φ u) (hne u hu0) (φ v₀.1.2)
    (hne _ v₀.2)
  let Q : Path w v₀ :=
    { toFun := fun t => ⟨⟨x₀, φ.symm (hj.somePath t)⟩, fun h =>
        hj.somePath_mem t (φ.symm.injective (h.trans (map_zero φ.symm).symm))⟩
      continuous_toFun := Continuous.subtype_mk
        ((FiberBundle.totalSpaceMk_isInducing E (TangentSpace I) x₀).continuous.comp
          (φ.symm.continuous.comp hj.somePath.continuous)) _
      source' := Subtype.ext (by simp [hu])
      target' := Subtype.ext (by simp [x₀]) }
  refine ⟨FundamentalGroup.fromPath (.mk (P.trans Q)), ?_⟩
  refine Path.Homotopic.Quotient.eq.2 ?_
  show ((P.trans Q).map (proj I F).continuous).Homotopic γ
  rw [show (P.trans Q).map (proj I F).continuous = γ.trans (Path.refl x₀) from
    Path.ext (funext fun t => ?_)]
  · exact Path.Homotopic.trans_refl γ
  · refine Eq.trans ?_ (Path.trans_apply (X := F) γ (Path.refl x₀) t).symm
    refine (congrArg (fun p : NonzeroTangent I F => p.1.proj) (Path.trans_apply P Q t)).trans ?_
    split_ifs
    · exact hP _
    · rfl

variable (v₀ : NonzeroTangent I F) (w : TangentSpace I v₀.1.proj)
  (hw : LinearIndependent ℝ ![v₀.1.2, w])

/-- The complex numbers without zero, in the fibre of a vector `v₀` with a vector `w` independent
of it: the exponential with `1` at `v₀` and `i` at `w`. -/
def fibreExp : C(ℂ, NonzeroTangent I F) :=
  ⟨fun z => ⟨⟨v₀.1.proj, (Complex.exp z).re • v₀.1.2 + (Complex.exp z).im • w⟩, fun h => by
      obtain ⟨hre, him⟩ := LinearIndependent.pair_iff.1 hw _ _ h
      exact Complex.exp_ne_zero z (Complex.ext hre him)⟩,
    Continuous.subtype_mk ((FiberBundle.totalSpaceMk_isInducing E (TangentSpace I)
      v₀.1.proj).continuous.comp (by fun_prop)) _⟩

omit [FiniteDimensional ℝ E] [T2Space F] in
theorem fibreExp_two_pi_I (t : ℝ) :
    fibreExp v₀ w hw (2 * π * t * Complex.I) = v₀.fibreLoop w hw t := by
  refine Subtype.ext (congrArg (TotalSpace.mk v₀.1.proj) ?_)
  rw [show (2 * (π : ℂ) * t * Complex.I) = ((2 * π * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

omit [FiniteDimensional ℝ E] [T2Space F] in
theorem fibreExp_int (k : ℤ) : fibreExp v₀ w hw (2 * π * k * Complex.I) = v₀ := by
  refine Subtype.ext (congrArg (TotalSpace.mk v₀.1.proj) ?_)
  rw [show (2 * (π : ℂ) * k * Complex.I) = k * (2 * π * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I]
  simp

/-- The straight loop of `k` turns in the fibre. -/
def turns (k : ℤ) : Path v₀ v₀ where
  toFun t := fibreExp v₀ w hw (2 * π * ((k : ℝ) * t : ℝ) * Complex.I)
  continuous_toFun := by fun_prop
  source' := by simpa using fibreExp_int v₀ w hw 0
  target' := by simpa using fibreExp_int v₀ w hw k

omit [FiniteDimensional ℝ E] [T2Space F] in
/-- The image of a path of exponents from zero to `2πik` is `k` turns. -/
theorem homotopic_turns (k : ℤ) {z : ℂ} (hz : z = 2 * π * k * Complex.I) (L : Path (0 : ℂ) z)
    (m : Path v₀ v₀) (h : ∀ t, fibreExp v₀ w hw (L t) = m t) : m.Homotopic (turns v₀ w hw k) := by
  subst hz
  have h0 : fibreExp v₀ w hw 0 = v₀ := by simpa using fibreExp_int v₀ w hw 0
  exact ⟨{ toFun := fun p => fibreExp v₀ w hw ((1 - (p.1 : ℝ) : ℝ) * L p.2 +
             (p.1 : ℝ) * (2 * π * ((k : ℝ) * p.2 : ℝ) * Complex.I))
           continuous_toFun := by fun_prop
           map_zero_left := fun t => by simpa using h t
           map_one_left := fun t => by simp [turns]
           prop' := fun s t ht => by
             rcases ht with rfl | ht
             · simpa [L.source, m.source] using h0
             · rw [Set.mem_singleton_iff] at ht
               subst ht
               have := fibreExp_int v₀ w hw k
               simpa [L.target, m.target, ← add_mul] using this }⟩

omit [FiniteDimensional ℝ E] [T2Space F] in
/-- Turns add. -/
theorem turns_add (j k : ℤ) :
    ((turns v₀ w hw j).trans (turns v₀ w hw k)).Homotopic (turns v₀ w hw (j + k)) := by
  let a : Path (0 : ℂ) (2 * π * j * Complex.I) :=
    ⟨⟨fun t => 2 * π * ((j : ℝ) * t : ℝ) * Complex.I, by fun_prop⟩, by simp, by simp⟩
  let b : Path (2 * π * j * Complex.I : ℂ) (2 * π * (j + k : ℤ) * Complex.I) :=
    ⟨⟨fun t => 2 * π * j * Complex.I + 2 * π * ((k : ℝ) * t : ℝ) * Complex.I, by fun_prop⟩,
      by simp, by simp; ring⟩
  refine homotopic_turns v₀ w hw (j + k) rfl (a.trans b) _ fun t => ?_
  simp only [Path.trans_apply]
  split_ifs
  · rfl
  · refine Subtype.ext (congrArg (TotalSpace.mk v₀.1.proj) ?_)
    simp only [b, Path.coe_mk_mk]
    rw [Complex.exp_add, show (2 * (π : ℂ) * j * Complex.I) = j * (2 * π * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, one_mul]

omit [T2Space F] in
/-- A loop in the fibre over the foot of `v₀` is homotopic to some turns. -/
theorem exists_homotopic_turns (hE : Module.finrank ℝ E = 2) (m : Path v₀ v₀)
    (hm : ∀ t, (m t).1.proj = v₀.1.proj) : ∃ k : ℤ, m.Homotopic (turns v₀ w hw k) := by
  let x₀ := v₀.1.proj
  let ψ : ℂ →ₗ[ℝ] E := Complex.reLm.smulRight (v₀.1.2 : E) + Complex.imLm.smulRight (w : E)
  have hψ : Function.Injective ψ := (injective_iff_map_eq_zero ψ).2 fun z h => by
    have hw' : LinearIndependent ℝ (M := E) ![(v₀.1.2 : E), (w : E)] := hw
    obtain ⟨hre, him⟩ := LinearIndependent.pair_iff.1 hw' z.re z.im h
    exact Complex.ext hre him
  let e : ℂ ≃L[ℝ] E := (LinearEquiv.ofBijective ψ ⟨hψ,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Complex.finrank_real_complex, hE])).1 hψ⟩).toContinuousLinearEquiv
  let τ := trivializationAt E (TangentSpace I) x₀
  have hx := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  let φ := τ.continuousLinearEquivAt ℝ x₀ hx
  let u : unitInterval → E := fun t => (τ (m t).1).2
  have hu : Continuous u := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact (ContinuousAt.comp' (τ.continuousAt
      (τ.mem_source.2 (show (m t).1.proj ∈ τ.baseSet by rw [hm]; exact hx)))
      (f := fun t => (m t).1) (continuous_subtype_val.comp m.continuous).continuousAt).snd
  let ζ : C(unitInterval, ℂ) := ⟨fun t => e.symm (φ.symm (u t)), e.symm.continuous.comp
    (φ.symm.continuous.comp hu)⟩
  have hmt : ∀ t, (m t).1 = ⟨x₀, φ.symm (u t)⟩ := fun t => by
    have := hm t
    generalize hp : (m t).1 = p at this
    obtain ⟨y, v⟩ := p
    obtain rfl : y = x₀ := this
    simp only [u, hp]
    exact congrArg (TotalSpace.mk x₀) (φ.symm_apply_apply v).symm
  have hcomb : ∀ t, (ζ t).re • (v₀.1.2 : E) + (ζ t).im • (w : E) = φ.symm (u t) := fun t =>
    e.apply_symm_apply (φ.symm (u t))
  have hζ : ∀ t, ζ t ≠ 0 := fun t h => by
    have h2 := hcomb t
    rw [h] at h2
    simp only [Complex.zero_re, Complex.zero_im, zero_smul, add_zero] at h2
    have h3 := (m t).2
    rw [hmt t] at h3
    exact h3 h2.symm
  have hζv : ∀ t, m t = v₀ → ζ t = 1 := fun t h => by
    apply e.injective
    refine (hcomb t).trans ?_
    have := congrArg Subtype.val h
    rw [hmt t] at this
    refine Eq.trans ?_ (show (v₀.1.2 : E) = (1 : ℝ) • v₀.1.2 + (0 : ℝ) • w by simp)
    exact TotalSpace.mk_inj.1 (this.trans (rfl : v₀.1 = ⟨x₀, v₀.1.2⟩))
  obtain ⟨L, hL0, hL⟩ := Complex.isCoveringMap_exp.exists_path_lifts
    ⟨fun t => (⟨ζ t, hζ t⟩ : {z : ℂ // z ≠ 0}), by fun_prop⟩ 0
    (Subtype.ext (by simpa using hζv 0 m.source))
  have hLt : ∀ t, Complex.exp (L t) = ζ t := fun t => congrArg Subtype.val (congrFun hL0 t)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, L 1 = k * (2 * π * Complex.I) :=
    Complex.exp_eq_one_iff.1 ((hLt 1).trans (hζv 1 m.target))
  refine ⟨k, homotopic_turns v₀ w hw k (z := L 1) (by rw [hk]; ring) ⟨L, hL, rfl⟩ m fun t => ?_⟩
  refine Subtype.ext ((hmt t).trans ?_).symm
  refine congrArg (TotalSpace.mk x₀) ?_
  show φ.symm (u t) = (Complex.exp (L t)).re • v₀.1.2 + (Complex.exp (L t)).im • w
  rw [hLt]
  exact (hcomb t).symm

omit [FiniteDimensional ℝ E] [T2Space F] in
/-- One turn is the class of the fibre loop. -/
theorem loopRepresents_turns_one : LoopRepresents (v₀.fibreLoop w hw)
    (FundamentalGroup.fromPath (.mk (turns v₀ w hw 1))) := by
  have h0 : v₀.fibreLoop w hw 0 = v₀ :=
    (fibreExp_two_pi_I v₀ w hw 0).symm.trans (by simpa using fibreExp_int v₀ w hw 0)
  refine ⟨(turns v₀ w hw 1).cast h0 h0, (Path.refl v₀).cast rfl h0, fun t => ?_, ?_⟩
  · simp only [Path.cast_coe, turns, Path.coe_mk_mk, Int.cast_one, one_mul]
    exact fibreExp_two_pi_I v₀ w hw t
  · refine congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 ?_)
    exact ((Path.Homotopic.trans_refl _).symm.trans
      ((Path.Homotopic.refl_trans _).symm.hcomp (Path.Homotopic.refl _)))

include hw in
/-- A homomorphism on loops of vectors that is `1` on one turn in the fibre is `1` on every loop
of vectors with null-homotopic feet. -/
theorem eq_one_of_map_proj_eq_one {M : Type*} [Group M] (hE : Module.finrank ℝ E = 2)
    (f : FundamentalGroup (NonzeroTangent I F) v₀ →* M)
    (hf : ∀ g, LoopRepresents (v₀.fibreLoop w hw) g → f g = 1)
    {g : FundamentalGroup (NonzeroTangent I F) v₀}
    (hg : FundamentalGroup.map (proj I F) v₀ g = 1) : f g = 1 := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := F) I
  obtain ⟨ℓ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  obtain ⟨G⟩ : (ℓ.map (proj I F).continuous).Homotopic (Path.refl v₀.1.proj) :=
    Path.Homotopic.Quotient.eq.1 hg
  obtain ⟨m, hm, hℓm⟩ := exists_fibre_loop (V := E) ℓ
    ⟨⟨fun p => G p, G.continuous⟩, fun t => G.apply_zero t, fun t => G.apply_one t,
      fun s => G.source s, fun s => G.target s⟩
  obtain ⟨k, hk⟩ := exists_homotopic_turns v₀ w hw hE m hm
  have e : FundamentalGroup.fromPath (.mk ℓ) = FundamentalGroup.fromPath (.mk (turns v₀ w hw k)) :=
    congrArg _ (Path.Homotopic.Quotient.eq.2 (hℓm.trans hk))
  show f (FundamentalGroup.fromPath (.mk ℓ)) = 1
  rw [e]
  let T : ℤ → M := fun j => f (FundamentalGroup.fromPath (.mk (turns v₀ w hw j)))
  have hadd : ∀ i j, T (i + j) = T i * T j := fun i j => by
    have hpath : FundamentalGroup.fromPath (.mk (turns v₀ w hw (i + j))) =
        FundamentalGroup.fromPath (.mk ((turns v₀ w hw j).trans (turns v₀ w hw i))) := by
      rw [add_comm i j]
      exact congrArg _ (Path.Homotopic.Quotient.eq.2 (turns_add v₀ w hw j i)).symm
    simp only [T, hpath]
    rw [← map_mul]
    exact congrArg f rfl
  let Φ : Multiplicative ℤ →* M := MonoidHom.mk' (fun j => T j.toAdd) fun a b => hadd _ _
  have h1 : Φ = 1 :=
    MonoidHom.ext_mint (by simpa [Φ, T] using hf _ (loopRepresents_turns_one v₀ w hw))
  exact DFunLike.congr_fun h1 (Multiplicative.ofAdd k)

end NonzeroTangent

namespace SpinStructure

/-- Two spin structures of a surface differ by exactly one homomorphism `π₁(F) → {±1}`. -/
theorem existsUnique_twist_eq (hE : Module.finrank ℝ E = 2) {v₀ : NonzeroTangent I F}
    (σ τ : SpinStructure v₀) : ∃! α, σ.twist α = τ := by
  have hsurj := NonzeroTangent.map_proj_surjective (by omega) v₀
  obtain ⟨w, hw⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := ℝ)
    (show 1 < Module.finrank ℝ (TangentSpace I v₀.1.proj) from hE.symm ▸ one_lt_two) v₀.2
  have hker : (FundamentalGroup.map (NonzeroTangent.proj I F) v₀).ker ≤ (σ.sign * τ.sign).ker :=
    fun g hg => NonzeroTangent.eq_one_of_map_proj_eq_one v₀ w hw hE (σ.sign * τ.sign) (fun g hg =>
      by rw [MonoidHom.mul_apply, σ.sign_fibre w hw g hg, τ.sign_fibre w hw g hg]; rfl) hg
  let α := MonoidHom.liftOfSurjective _ hsurj ⟨σ.sign * τ.sign, hker⟩
  have hα : ∀ g, α (FundamentalGroup.map (NonzeroTangent.proj I F) v₀ g) = σ.sign g * τ.sign g :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨_, hker⟩
  have key : ∀ β, σ.twist β = τ ↔ ∀ g, σ.sign g * β (FundamentalGroup.map _ v₀ g) = τ.sign g :=
    fun β => ⟨fun h g => congrArg (fun s : SpinStructure v₀ => s.sign g) h, fun h => by
      obtain ⟨_, _, _, s, _⟩ := τ
      simp only [SpinStructure.twist, SpinStructure.mk.injEq]
      exact MonoidHom.ext h⟩
  refine ⟨α, (key α).2 fun g => ?_, fun β hβ => MonoidHom.ext fun a => ?_⟩
  · rw [hα, ← mul_assoc, Int.units_mul_self, one_mul]
  · obtain ⟨g, rfl⟩ := hsurj a
    rw [hα, ← (key β).1 hβ g, ← mul_assoc, Int.units_mul_self, one_mul]

end SpinStructure

end Canon
