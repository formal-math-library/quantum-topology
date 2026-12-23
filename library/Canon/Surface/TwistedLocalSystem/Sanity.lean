/-
Tests of the twisted local systems on a surface.
-/
import Canon.AlgebraicGeometry.Group.Reductive.TitsLift.Sanity
import Canon.Lemmas.Surface.SpinStructureChart
import Canon.Lemmas.Surface.TwistedLocalSystem
import Canon.Surface.TwistedLocalSystem
import Canon.Topology.LocalSystem.Sanity

/-!
# Tests of `Surface.TwistedLocalSystem`

* The source's form: a local system on the bundle of nonzero tangent vectors underlies a twisted
  local system exactly when its monodromy representation, at every base point, sends the
  elements of the fundamental group which represent a fibre circle to `s_G`
  (`exists_toLocalSystem_eq_iff`).
* The source's exact sequence on a surface with a global chart in the complex plane: the class
  `σ_S` of a fibre circle is central (`commute_of_representsLoop_fibreCircle`) and generates the
  kernel of the map to the fundamental group of the surface
  (`exists_eq_zpow_of_map_proj_eq_one`).
* The source's form with one generator `σ_S`, on a path-connected surface with a global chart,
  such as the plane or the punctured plane: a `GL₂(ℝ)`-local system underlies a twisted one
  exactly when its monodromy on one class `σ_S` is the matrix `-1 = s_G`
  (`exists_toLocalSystem_eq_iff_of_hasGlobalChart`).
* Example: for `GL₂(ℝ)` the plane has a twisted local system (`nonempty_plane`), and only one up
  to isomorphism (`isomorphic_plane`); it has no continuous section, so it is not the product
  (`not_exists_section_plane`), and a lift of the unit circle of the tangent plane at the origin
  ends at the translate by the matrix `-1` of its starting point (`lift_unitCircle_plane`).
* Example: the punctured plane has two twisted local systems for `GL₂(ℝ)` that are not isomorphic
  (`exists_not_isomorphic_units`).
* Example: for `GL₃(ℝ)`, where `s_G = 1`, the product local system is twisted
  (`exists_section_gl3`).
* Non-examples: the product local system for `GL₂(ℝ)`; any local system when the second family
  of one-parameter subgroups is not opposite to the pinning (`isEmpty_scaledLower`).
-/

namespace Surface.TwistedLocalSystemSanity

open scoped Manifold

open Manifold Manifold.PuncturedTangentBundle HopfAlgebra HopfAlgebra.SplitReductiveGroup
  MulOpposite Topology.LocalSystem

attribute [local instance] Complex.finrank_real_complex_fact

section General

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
  {G : SplitReductiveGroup k H ι X Y} [G.rootDatum.IsReduced] {p : G.Pinning}
  {y : p.base.support → (H →ₐ[k] Polynomial k)} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)] {M : Type*} [TopologicalSpace M]
  {I : ModelWithCorners ℝ E M} {S : Type*} [TopologicalSpace S] [ChartedSpace M S]
  [IsManifold I 1 S]

/-- Junk input: when the family `y` is not opposite to the pinning there is no `s_G`, and no
twisted local system. -/
theorem isEmpty_of_not_isOpposite (hy : ¬ p.IsOpposite y) :
    IsEmpty (TwistedLocalSystem p y I S) :=
  ⟨fun T => by
    obtain ⟨s, hs, -⟩ := T.monodromy_fibreCircle
    exact hy hs.1⟩

/-- The source's form of the definition: a local system `L` on the bundle of nonzero tangent
vectors underlies a twisted local system exactly when its monodromy representation, at every
point `e₀` of the total space, has the value `s_G` on every element of the fundamental group
that represents a fibre circle. -/
theorem exists_toLocalSystem_eq_iff
    (L : Topology.LocalSystem (Points k H k) (PuncturedTangentBundle I S)) :
    (∃ T : TwistedLocalSystem p y I S, T.toLocalSystem = L) ↔
      ∃ s : Points k H k, p.IsSG y s ∧
        ∀ (v₀ : PuncturedTangentBundle I S) (e₀ : L.proj ⁻¹' {v₀})
          (g : FundamentalGroup (PuncturedTangentBundle I S) v₀)
          (v : PuncturedTangentBundle I S) (e : TangentSpace I v.1.1)
          (h : LinearIndependent ℝ ![v.1.2, e]),
          FundamentalGroup.RepresentsLoop g (fibreCircle v e h) → L.monodromy e₀ g = s := by
  constructor
  · rintro ⟨T, rfl⟩
    obtain ⟨s, hs, hT⟩ := T.monodromy_fibreCircle
    refine ⟨s, hs, fun v₀ e₀ g v e h ⟨q, hq⟩ => ?_⟩
    have cov := T.toLocalSystem.isCoveringMap_proj
    let Lq := cov.liftPath (q : C(unitInterval, _)) e₀ (q.source.trans e₀.2.symm)
    have hLq : ∀ t, T.proj (Lq t) = q t := fun t => congrFun (cov.liftPath_lifts _ _ _) t
    have h1 := T.toLocalSystem.toPrincipalBundleB.holonomy_mulEquivOfPath_of_lift q e₀
      Lq.continuous hLq (cov.liftPath_zero _ _ _) g
    rw [hq] at h1
    have h0 : (FundamentalGroup.circleLoop (fibreCircle v e h) : C(unitInterval, _)) 0 =
        T.proj (Lq 1) := (Path.source _).trans ((hLq 1).trans q.target).symm
    let Γ := cov.liftPath (FundamentalGroup.circleLoop (fibreCircle v e h) : C(unitInterval, _))
      (Lq 1) h0
    have hΓ : ∀ t, T.proj (Γ t) = FundamentalGroup.circleLoop (fibreCircle v e h) t :=
      fun t => congrFun (cov.liftPath_lifts _ _ _) t
    have hΓ0 : Γ 0 = Lq 1 := cov.liftPath_zero _ _ _
    have h2 := T.toLocalSystem.op_monodromy_smul_eq_of_lift
      ⟨Lq 1, (hLq 1).trans q.target⟩ (FundamentalGroup.circleLoop (fibreCircle v e h))
      Γ.continuous hΓ hΓ0
    have h3 := hT v e h Γ hΓ
    rw [hΓ0] at h3
    have := T.toLocalSystem.isQuotientCoveringMap_proj.isCancelSMul
    have h4 := op_injective (IsCancelSMul.right_cancel _ _ _ (h2.trans h3))
    exact h1.symm.trans h4
  · rintro ⟨s, hs, hL⟩
    refine ⟨⟨L, s, hs, fun v e h Γ hΓ => ?_⟩, rfl⟩
    have h1 := hL _ ⟨Γ 0, (hΓ 0).trans (Path.source _)⟩ _ v e h
      (FundamentalGroup.representsLoop_circleClass (fibreCircle v e h))
    have h2 := L.op_monodromy_smul_eq_of_lift ⟨Γ 0, (hΓ 0).trans (Path.source _)⟩
      (FundamentalGroup.circleLoop (fibreCircle v e h)) Γ.continuous hΓ rfl
    rw [← h2]
    exact congrArg (fun a => op a • Γ 0) h1

/-- If a twisted local system on a nonempty surface has a continuous section, for instance if it
is the product, then `s_G = e`: the lift of a fibre circle along the section closes up. -/
theorem isSG_one_of_section [Nonempty S] (T : TwistedLocalSystem p y I S)
    {σ : PuncturedTangentBundle I S → T.TotalSpace} (hσ : Continuous σ)
    (hσp : ∀ x, T.proj (σ x) = x) : p.IsSG y 1 := by
  obtain ⟨s, hs, hT⟩ := T.monodromy_fibreCircle
  obtain ⟨x⟩ := ‹Nonempty S›
  have hE : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ)
      (by rw [Fact.out (p := Module.finrank ℝ E = 2)]; norm_num)
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  obtain ⟨e, he⟩ := exists_linearIndependent_pair_of_one_lt_finrank
    (by rw [Fact.out (p := Module.finrank ℝ E = 2)]; norm_num : 1 < Module.finrank ℝ E) hw
  let v : PuncturedTangentBundle I S := ⟨⟨x, w⟩, hw⟩
  let Γ : C(unitInterval, T.TotalSpace) :=
    ⟨fun t => σ (FundamentalGroup.circleLoop (fibreCircle v e he) t),
      hσ.comp (FundamentalGroup.circleLoop (fibreCircle v e he)).continuous⟩
  have h1 : Γ 1 = op s • Γ 0 := hT v e he Γ fun t => hσp _
  have h2 : Γ 1 = Γ 0 :=
    congrArg σ ((Path.target _).trans (Path.source _).symm)
  have h3 : s = 1 := T.toLocalSystem.eq_one_of_smul_eq (h1.symm.trans h2)
  exact h3 ▸ hs

/-- If `s_G = e`, the product of the bundle of nonzero tangent vectors with the group is a
twisted local system: there is a twisted local system with a continuous section. -/
theorem exists_section_of_isSG_one (h1 : p.IsSG y 1) :
    ∃ (T : TwistedLocalSystem p y I S) (σ : PuncturedTangentBundle I S → T.TotalSpace),
      Continuous σ ∧ ∀ x, T.proj (σ x) = x := by
  obtain ⟨L, σ, hσ, hσp⟩ :=
    Topology.LocalSystem.exists_section (Points k H k) (PuncturedTangentBundle I S)
  refine ⟨⟨L, 1, h1, fun v e h Γ hΓ => ?_⟩, σ, hσ, hσp⟩
  rw [op_one, one_smul]
  exact L.eq_of_section hσ hσp Γ
    ((hΓ 1).trans ((Path.target _).trans ((hΓ 0).trans (Path.source _)).symm))

end General

section GL2

open ReductivePinningSanity.GL2 HopfAlgebra.GL2RealPoints
  HopfAlgebra.SplitReductiveGroup.TitsLiftTests

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M} {S : Type*} [TopologicalSpace S]
  [ChartedSpace M S] [IsManifold I 1 S]

/-- Non-example: for `GL₂(ℝ)`, where `s_G = -1`, a twisted local system on a nonempty surface
has no continuous section; in particular the product local system is not twisted. -/
theorem not_exists_section [Nonempty S]
    {y : (gl2Pinning (k := ℝ)).base.support → (GL2 ℝ →ₐ[ℝ] Polynomial ℝ)}
    (T : TwistedLocalSystem (gl2Pinning (k := ℝ)) y I S) :
    ¬ ∃ σ : PuncturedTangentBundle I S → T.TotalSpace, Continuous σ ∧ ∀ x, T.proj (σ x) = x := by
  rintro ⟨σ, hσ, hσp⟩
  exact not_isSG_one _ (isSG_one_of_section T hσ hσp)

/-- Non-example on the plane, for the standard pinning of `GL₂(ℝ)` with the lower unitriangular
subgroup: no twisted local system has a continuous section. -/
theorem not_exists_section_plane
    (T : TwistedLocalSystem (gl2Pinning (k := ℝ)) (fun _ => rootHomGL2 ℝ false) 𝓘(ℝ, ℂ) ℂ) :
    ¬ ∃ σ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ → T.TotalSpace,
      Continuous σ ∧ ∀ x, T.proj (σ x) = x :=
  not_exists_section T

/-- Junk input: the one-parameter subgroup `t ↦ (1 0; 2t 1)` is not opposite to the standard
pinning of `GL₂`, and there is no twisted local system for it. -/
theorem isEmpty_scaledLower :
    IsEmpty (TwistedLocalSystem (gl2Pinning (k := ℝ)) (fun _ => scaledLower) 𝓘(ℝ, ℂ) ℂ) :=
  isEmpty_of_not_isOpposite not_isOpposite_scaledLower

/-- Value of the monodromy representation for `GL₂(ℝ)`: on every element of the fundamental
group that represents a fibre circle it is the matrix `-1`. -/
theorem entry_monodromy
    (T : TwistedLocalSystem (gl2Pinning (k := ℝ)) (fun _ => rootHomGL2 ℝ false) I S)
    {v₀ : PuncturedTangentBundle I S} (e₀ : T.proj ⁻¹' {v₀})
    {g : FundamentalGroup (PuncturedTangentBundle I S) v₀} {v : PuncturedTangentBundle I S}
    {e : TangentSpace I v.1.1} {h : LinearIndependent ℝ ![v.1.2, e]}
    (hg : FundamentalGroup.RepresentsLoop g (fibreCircle v e h)) (a b : Fin 2) :
    entry (T.toLocalSystem.monodromy e₀ g) a b = !![-1, 0; 0, -1] a b := by
  obtain ⟨s, hs, hT⟩ := (exists_toLocalSystem_eq_iff T.toLocalSystem).1 ⟨T, rfl⟩
  rw [hT v₀ e₀ g v e h hg]
  exact (isSG_lower_iff s).1 hs a b

/-- Value on the plane for `GL₂(ℝ)`: every lift of the loop `t ↦ exp (2πit)` of tangent vectors
at the origin ends at the translate of its starting point by the matrix `-1`. -/
theorem lift_unitCircle_plane
    (T : TwistedLocalSystem (gl2Pinning (k := ℝ)) (fun _ => rootHomGL2 ℝ false) 𝓘(ℝ, ℂ) ℂ)
    (Γ : C(unitInterval, T.TotalSpace))
    (hΓ : ∀ t : unitInterval, (T.proj (Γ t)).1 =
      (⟨0, Complex.exp (2 * Real.pi * t * Complex.I)⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)) :
    ∃ g : Points ℝ (GL2 ℝ) ℝ, (∀ a b, entry g a b = !![-1, 0; 0, -1] a b) ∧
      Γ 1 = op g • Γ 0 := by
  obtain ⟨s, hs, hT⟩ := T.monodromy_fibreCircle
  have h : LinearIndependent ℝ ![(1 : ℂ), Complex.I] := by
    simpa using linearIndependent_mul_I (one_ne_zero : (1 : ℂ) ≠ 0)
  refine ⟨s, (isSG_lower_iff s).1 hs,
    hT ⟨⟨0, (1 : ℂ)⟩, (one_ne_zero : (1 : ℂ) ≠ 0)⟩ Complex.I h Γ fun t => Subtype.ext ?_⟩
  rw [hΓ t, circleLoop_fibreCircle_plane]

/-- The homomorphism from `{1, -1}` to a group which sends `-1` to an element `s` of square
`1`. -/
def signHom {A : Type*} [Group A] (s : A) (hs : s * s = 1) : ℤˣ →* A where
  toFun u := if u = 1 then 1 else s
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;> simp [hs]

/-- The homomorphism `signHom s` sends `-1` to `s`. -/
theorem signHom_neg_one {A : Type*} [Group A] (s : A) (hs : s * s = 1) :
    signHom s hs (-1) = s := by
  change (if (-1 : ℤˣ) = 1 then 1 else s) = s
  rw [if_neg (by decide)]

section GlobalChart

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ ℂ H} {S : Type*}
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S] [HasGlobalChart H S]

/-- The source's exact sequence, on a surface with a global chart in the complex plane: the
kernel of the map from the fundamental group of the bundle of nonzero tangent vectors to the
fundamental group of the surface is generated by the class `σ` of a fibre circle.  Every element
of the kernel is a power `σ ^ n`, and its mod 2 winding number is `(-1) ^ n`. -/
theorem exists_eq_zpow_of_map_proj_eq_one {v₀ : PuncturedTangentBundle I S}
    {f : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    (hf : FundamentalGroup.RepresentsLoop f
      (fibreCircle v₀ (rotatedVector v₀) (linearIndependent_rotatedVector v₀)))
    {g : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    (hg : FundamentalGroup.map proj v₀ g = 1) :
    ∃ n : ℤ, g = f ^ n ∧ FundamentalGroup.windingSign (direction I S) v₀ g = (-1) ^ n := by
  have hφf : Circle.fundamentalGroupEquiv (direction I S v₀)
      (FundamentalGroup.map (direction I S) v₀ f) = Multiplicative.ofAdd 1 := by
    rw [(Circle.representsLoop_iff _ _).1 (hf.map (direction I S)),
      degree_direction_comp_fibreCircle_rotatedVector]
  refine ⟨Multiplicative.toAdd (Circle.fundamentalGroupEquiv (direction I S v₀)
    (FundamentalGroup.map (direction I S) v₀ g)), ?_, rfl⟩
  rw [← mul_inv_eq_one]
  apply eq_one_of_map_proj_of_map_direction
  · rw [map_mul, map_inv, map_zpow, hg, map_proj_eq_one_of_representsLoop_fibreCircle hf,
      one_zpow, inv_one, mul_one]
  · apply (Circle.fundamentalGroupEquiv (direction I S v₀)).injective
    rw [map_mul, map_inv, map_zpow, map_mul, map_inv, map_zpow, hφf, ← ofAdd_zsmul,
      smul_eq_mul, mul_one, ofAdd_toAdd, mul_inv_cancel, map_one]

/-- The source's exact sequence, on a surface with a global chart in the complex plane: the
class of a fibre circle is central in the fundamental group of the bundle of nonzero tangent
vectors. -/
theorem commute_of_representsLoop_fibreCircle {v₀ v : PuncturedTangentBundle I S}
    {e : TangentSpace I v.1.1} {h : LinearIndependent ℝ ![v.1.2, e]}
    {f : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    (hf : FundamentalGroup.RepresentsLoop f (fibreCircle v e h))
    (g : FundamentalGroup (PuncturedTangentBundle I S) v₀) : Commute f g := by
  have hc : ∀ a b : FundamentalGroup Circle (direction I S v₀), a * b = b * a := fun a b => by
    apply (Circle.fundamentalGroupEquiv (direction I S v₀)).injective
    rw [map_mul, map_mul, mul_comm]
  have h1 : f * g * (g * f)⁻¹ = 1 := by
    apply eq_one_of_map_proj_of_map_direction
    · rw [map_mul, map_mul, map_inv, map_mul,
        map_proj_eq_one_of_representsLoop_fibreCircle hf, one_mul, mul_one, mul_inv_cancel]
    · rw [map_mul, map_mul, map_inv, map_mul,
        hc (FundamentalGroup.map (direction I S) v₀ g), mul_inv_cancel]
  exact mul_inv_eq_one.1 h1

/-- The source's form on a path-connected surface with a global chart in the complex plane, for
instance the punctured plane, with one generator `σ_S`: a `GL₂(ℝ)`-local system on the bundle of
nonzero tangent vectors underlies a twisted local system exactly when its monodromy, at one
point `e₀` of the total space, on one element `f` of the fundamental group that represents the
fibre circle through the base vector, is the matrix `-1`. -/
theorem exists_toLocalSystem_eq_iff_of_hasGlobalChart [PathConnectedSpace S]
    (L : Topology.LocalSystem (Points ℝ (GL2 ℝ) ℝ) (PuncturedTangentBundle I S))
    {v₀ : PuncturedTangentBundle I S} (e₀ : L.proj ⁻¹' {v₀})
    {f : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    (hf : FundamentalGroup.RepresentsLoop f
      (fibreCircle v₀ (rotatedVector v₀) (linearIndependent_rotatedVector v₀))) :
    (∃ T : TwistedLocalSystem (gl2Pinning (k := ℝ)) (fun _ => rootHomGL2 ℝ false) I S,
        T.toLocalSystem = L) ↔
      ∀ a b, entry (L.monodromy e₀ f) a b = !![-1, 0; 0, -1] a b := by
  constructor
  · rintro ⟨T, rfl⟩
    exact entry_monodromy T e₀ hf
  · intro hL
    have hs : (gl2Pinning (k := ℝ)).IsSG (fun _ => rootHomGL2 ℝ false) (L.monodromy e₀ f) :=
      (isSG_lower_iff _).2 hL
    have hss := isSG_mul_self hs
    refine (exists_toLocalSystem_eq_iff L).2 ⟨_, hs, fun v₁ e₁ g v e h hg => ?_⟩
    have hpc : PathConnectedSpace (PuncturedTangentBundle I S) := pathConnectedSpace
    let r : Path v₀ v₁ := PathConnectedSpace.somePath v₀ v₁
    have cov := L.isCoveringMap_proj
    let Lr := cov.liftPath (r : C(unitInterval, _)) e₀ (r.source.trans e₀.2.symm)
    have hLr : ∀ t, L.proj (Lr t) = r t := fun t => congrFun (cov.liftPath_lifts _ _ _) t
    have hg' : FundamentalGroup.RepresentsLoop
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath r).symm g) (fibreCircle v e h) := by
      rw [← FundamentalGroup.representsLoop_mulEquivOfPath_iff r, MulEquiv.apply_symm_apply]
      exact hg
    have h1 := L.toPrincipalBundleB.holonomy_mulEquivOfPath_of_lift r e₀ Lr.continuous hLr
      (cov.liftPath_zero _ _ _) ((FundamentalGroup.fundamentalGroupMulEquivOfPath r).symm g)
    rw [MulEquiv.apply_symm_apply] at h1
    obtain ⟨n, hn, hw⟩ := exists_eq_zpow_of_map_proj_eq_one hf
      (map_proj_eq_one_of_representsLoop_fibreCircle hg')
    rw [windingSign_direction_of_representsLoop_fibreCircle hg'] at hw
    have h2 : L.monodromy e₀ ((FundamentalGroup.fundamentalGroupMulEquivOfPath r).symm g) =
        L.monodromy e₀ f := by
      rw [hn, map_zpow, ← signHom_neg_one (L.monodromy e₀ f) hss, ← map_zpow, ← hw]
    obtain ⟨a, ha⟩ := L.exists_monodromy_eq_conj ⟨Lr 1, (hLr 1).trans r.target⟩ e₁
    have h3 : L.monodromy ⟨Lr 1, (hLr 1).trans r.target⟩ g = L.monodromy e₀ f := h1.trans h2
    rw [ha, h3, ← isSG_central hs a, mul_assoc, mul_inv_cancel, mul_one]

end GlobalChart

/-- The fundamental group of the bundle of nonzero tangent vectors of the plane is infinite
cyclic, generated by the class `σ` of a fibre circle: every element is a power `σ ^ n`, and its
mod 2 winding number is `(-1) ^ n`. -/
theorem exists_eq_zpow_plane {v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ}
    {f : FundamentalGroup (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ) v₀}
    (hf : FundamentalGroup.RepresentsLoop f
      (fibreCircle v₀ (rotatedVector v₀) (linearIndependent_rotatedVector v₀)))
    (g : FundamentalGroup (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ) v₀) :
    ∃ n : ℤ, g = f ^ n ∧
      FundamentalGroup.windingSign (direction 𝓘(ℝ, ℂ) ℂ) v₀ g = (-1) ^ n := by
  have hφf : Circle.fundamentalGroupEquiv (direction 𝓘(ℝ, ℂ) ℂ v₀)
      (FundamentalGroup.map (direction 𝓘(ℝ, ℂ) ℂ) v₀ f) = Multiplicative.ofAdd 1 := by
    rw [(Circle.representsLoop_iff _ _).1 (hf.map (direction 𝓘(ℝ, ℂ) ℂ)),
      degree_direction_comp_fibreCircle_rotatedVector]
  refine ⟨Multiplicative.toAdd (Circle.fundamentalGroupEquiv (direction 𝓘(ℝ, ℂ) ℂ v₀)
    (FundamentalGroup.map (direction 𝓘(ℝ, ℂ) ℂ) v₀ g)), ?_, rfl⟩
  apply map_direction_injective v₀
  apply (Circle.fundamentalGroupEquiv (direction 𝓘(ℝ, ℂ) ℂ v₀)).injective
  rw [map_zpow, map_zpow, hφf, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]

/-- On the plane any two twisted local systems for `GL₂(ℝ)` are isomorphic: the fundamental group
of the bundle of nonzero tangent vectors is generated by the class of a fibre circle, on which
both monodromies are `s_G`. -/
theorem isomorphic_plane
    (T T' : TwistedLocalSystem (gl2Pinning (k := ℝ)) (fun _ => rootHomGL2 ℝ false) 𝓘(ℝ, ℂ) ℂ) :
    Isomorphic T.toLocalSystem T'.toLocalSystem := by
  have hpc : PathConnectedSpace (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ) := pathConnectedSpace
  have hlpc := locallyPathConnectedSpace_vectorSpace ℂ
  let v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ :=
    ⟨⟨0, (1 : ℂ)⟩, (one_ne_zero : (1 : ℂ) ≠ 0)⟩
  obtain ⟨q, hq⟩ := T.toLocalSystem.surjective_proj v₀
  obtain ⟨q', hq'⟩ := T'.toLocalSystem.surjective_proj v₀
  obtain ⟨f, hf⟩ := exists_representsLoop_fibreCircle v₀ (rotatedVector v₀)
    (linearIndependent_rotatedVector v₀)
  refine (isomorphic_iff_monodromy_conj T.toLocalSystem T'.toLocalSystem ⟨q, hq⟩ ⟨q', hq'⟩).2
    ⟨1, fun g => ?_⟩
  obtain ⟨n, rfl, -⟩ := exists_eq_zpow_plane hf g
  have h1 : T'.toLocalSystem.monodromy ⟨q', hq'⟩ f = T.toLocalSystem.monodromy ⟨q, hq⟩ f :=
    point_ext fun a b => by
      have h2 := entry_monodromy T' ⟨q', hq'⟩ hf a b
      have h3 := entry_monodromy T ⟨q, hq⟩ hf a b
      simp only [entry] at h2 h3
      rw [h2, h3]
  rw [map_zpow, map_zpow, h1, one_mul, inv_one, mul_one]

/-- Example: the plane has a twisted local system for `GL₂(ℝ)` with its standard pinning.  Its
monodromy representation is the mod 2 winding number of the direction of the tangent vectors,
with values `1` and `s_G = -1`. -/
theorem nonempty_plane :
    Nonempty (TwistedLocalSystem (gl2Pinning (k := ℝ)) (fun _ => rootHomGL2 ℝ false)
      𝓘(ℝ, ℂ) ℂ) := by
  obtain ⟨s, hs⟩ : ∃ s, (gl2Pinning (k := ℝ)).IsSG (fun _ => rootHomGL2 ℝ false) s :=
    ⟨_, isOpposite_lower, ⟨[⟨true, Finset.mem_singleton_self true⟩],
      (isReducedWordOfLongest_gl2_iff _).2 rfl⟩, fun w hw => by
        obtain rfl := eq_singleton_of_isReducedWordOfLongest hw
        rfl⟩
  let v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ :=
    ⟨⟨0, (1 : ℂ)⟩, (one_ne_zero : (1 : ℂ) ≠ 0)⟩
  have hpc : PathConnectedSpace (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ) := pathConnectedSpace
  have hlpc := locallyPathConnectedSpace_vectorSpace ℂ
  obtain ⟨L, e₀, hL⟩ := Topology.LocalSystem.exists_monodromy_eq
    (semilocallySimplyConnected_vectorSpace ℂ)
    ((signHom s (isSG_mul_self hs)).comp
      (FundamentalGroup.windingSign (direction 𝓘(ℝ, ℂ) ℂ) v₀))
  obtain ⟨f, hf⟩ := exists_representsLoop_fibreCircle v₀ (rotatedVector v₀)
    (linearIndependent_rotatedVector v₀)
  obtain ⟨T, -⟩ := (exists_toLocalSystem_eq_iff_of_hasGlobalChart L e₀ hf).2 (by
    rw [hL, MonoidHom.comp_apply, windingSign_direction_of_representsLoop_fibreCircle hf,
      signHom_neg_one]
    exact (isSG_lower_iff s).1 hs)
  exact ⟨T⟩

/-- Example on a surface that is not simply connected: the punctured plane has two twisted local
systems for `GL₂(ℝ)` that are not isomorphic.  Both have the monodromy `s_G = -1` on the class of
a fibre circle; around the puncture one has trivial monodromy on some loop of tangent vectors
on which the monodromy of the other is `-1`. -/
theorem exists_not_isomorphic_units :
    ∃ T T' : TwistedLocalSystem (gl2Pinning (k := ℝ)) (fun _ => rootHomGL2 ℝ false)
        𝓘(ℝ, ℂ) ℂˣ, ¬ Isomorphic T.toLocalSystem T'.toLocalSystem := by
  obtain ⟨s, hs⟩ : ∃ s, (gl2Pinning (k := ℝ)).IsSG (fun _ => rootHomGL2 ℝ false) s :=
    ⟨_, isOpposite_lower, ⟨[⟨true, Finset.mem_singleton_self true⟩],
      (isReducedWordOfLongest_gl2_iff _).2 rfl⟩, fun w hw => by
        obtain rfl := eq_singleton_of_isReducedWordOfLongest hw
        rfl⟩
  have hss := isSG_mul_self hs
  have hpcS : PathConnectedSpace ℂˣ := pathConnectedSpace_units_complex
  have hpc : PathConnectedSpace (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ) := pathConnectedSpace
  have hlpc : LocallyPathConnectedSpace (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ) :=
    locallyPathConnectedSpace_of_hasGlobalChart Units.isOpenEmbedding_val
  have hslsc : SemilocallySimplyConnected (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ) :=
    semilocallySimplyConnected_of_hasGlobalChart Units.isOpenEmbedding_val
  let w₁ := FundamentalGroup.windingSign (direction 𝓘(ℝ, ℂ) ℂˣ) unitsBase
  let w₂ := (FundamentalGroup.windingSign unitsDirection (proj unitsBase)).comp
    (FundamentalGroup.map proj unitsBase)
  obtain ⟨L, e₀, hL⟩ := Topology.LocalSystem.exists_monodromy_eq hslsc ((signHom s hss).comp w₁)
  obtain ⟨L', e₀', hL'⟩ := Topology.LocalSystem.exists_monodromy_eq hslsc
    ((signHom s hss).comp (w₁ * w₂))
  obtain ⟨f, hf⟩ := exists_representsLoop_fibreCircle unitsBase (rotatedVector unitsBase)
    (linearIndependent_rotatedVector unitsBase)
  have hw₁ : w₁ f = -1 := windingSign_direction_of_representsLoop_fibreCircle hf
  have hw₂ : w₂ f = 1 := by
    show FundamentalGroup.windingSign unitsDirection (proj unitsBase)
      (FundamentalGroup.map proj unitsBase f) = 1
    rw [map_proj_eq_one_of_representsLoop_fibreCircle hf, map_one]
  obtain ⟨T, hT⟩ := (exists_toLocalSystem_eq_iff_of_hasGlobalChart L e₀ hf).2 (by
    rw [hL, MonoidHom.comp_apply, hw₁, signHom_neg_one]
    exact (isSG_lower_iff s).1 hs)
  obtain ⟨T', hT'⟩ := (exists_toLocalSystem_eq_iff_of_hasGlobalChart L' e₀' hf).2 (by
    rw [hL', MonoidHom.comp_apply, MonoidHom.mul_apply, hw₁, hw₂, mul_one, signHom_neg_one]
    exact (isSG_lower_iff s).1 hs)
  refine ⟨T, T', ?_⟩
  rw [hT, hT']
  intro hiso
  obtain ⟨a, ha⟩ := (isomorphic_iff_monodromy_conj L L' e₀ e₀').1 hiso
  obtain ⟨g, hg⟩ := exists_windingSign_unitsDirection_map_proj
  have hg' : w₂ g = -1 := hg
  have h1 := ha g
  rw [hL, hL', MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.mul_apply, hg'] at h1
  have hs1 : s ≠ 1 := fun h => not_isSG_one _ (h ▸ hs)
  rcases Int.units_eq_one_or (w₁ g) with h2 | h2
  · rw [h2, one_mul, signHom_neg_one, map_one, mul_one, mul_inv_cancel] at h1
    exact hs1 h1
  · rw [h2, signHom_neg_one] at h1
    have h3 : (-1 : ℤˣ) * -1 = 1 := by decide
    rw [h3, map_one, ← isSG_central hs a, mul_assoc, mul_inv_cancel, mul_one] at h1
    exact hs1 h1.symm

end GL2

section GL3

open HopfAlgebra.GLThree RootPairingExamples

/-- Example with `s_G = e`: for `GL₃(ℝ)` with its standard pinning, the plane has a twisted
local system with a continuous section, the product local system. -/
theorem exists_section_gl3 :
    ∃ (T : TwistedLocalSystem (gl3Pinning (k := ℝ))
        (fun i => rootHomGL3 ℝ (gl3.reflectionPerm i i)) 𝓘(ℝ, ℂ) ℂ)
      (σ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ → T.TotalSpace),
      Continuous σ ∧ ∀ x, T.proj (σ x) = x :=
  exists_section_of_isSG_one ((TitsLiftTestsGLThree.isSG_lower_iff 1).2 rfl)

end GL3

end Surface.TwistedLocalSystemSanity
