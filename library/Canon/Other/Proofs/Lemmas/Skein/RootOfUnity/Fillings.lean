import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.CoreExterior
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CoreShadow
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.ShadowTransport
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.Transport
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Shadows after filling cores

A non-zero functional with a shadow on the skein module of the complement of the cores of finitely
many tubes and of finitely many points gives one on the skein module of the manifold, if the
shadow is not `± 2` at any core: the cores are filled one at a time and the points do not matter.

## Main results

* `Canon.Skein.mem_shadowSupport_of_fillings`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

namespace Skein

/-- The complement of the cores of some of the tubes and of finitely many points. -/
def coresComplement {ι : Type*} (τ : ι → Circle × ℂ → M) (hτ : ∀ i, Continuous (τ i))
    (S : Finset ι) (P : Finset M) : TopologicalSpace.Opens M :=
  ⟨((⋃ i ∈ S, range fun z : Circle => τ i (z, 0)) ∪ P)ᶜ, (IsClosed.union
    (S.finite_toSet.isClosed_biUnion fun i _ =>
      (isCompact_range ((hτ i).comp (by fun_prop))).isClosed)
    P.finite_toSet.isClosed).isOpen_compl⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [ChartedSpace H M] in
lemma mem_coresComplement {ι : Type*} {τ : ι → Circle × ℂ → M} {hτ : ∀ i, Continuous (τ i)}
    {S : Finset ι} {P : Finset M} {x : M} :
    x ∈ coresComplement τ hτ S P ↔
      (∀ i ∈ S, x ∉ range fun z : Circle => τ i (z, 0)) ∧ x ∉ P := by
  show x ∈ ((⋃ i ∈ S, range fun z : Circle => τ i (z, 0)) ∪ (P : Set M))ᶜ ↔ _
  simp only [mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists, Finset.mem_coe]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [ChartedSpace H M] in
/-- A tube avoids the cores of the others and the points. -/
lemma apply_mem_coresComplement {ι : Type*} {τ : ι → Circle × ℂ → M} {hτ : ∀ i, Continuous (τ i)}
    (hd : Pairwise fun i j => Disjoint (range (τ i)) (range (τ j))) {P : Finset M}
    (hP : ∀ i, ∀ p ∈ P, p ∉ range (τ i)) {S : Finset ι} {i : ι} (hiS : i ∉ S) (p : Circle × ℂ) :
    τ i p ∈ coresComplement τ hτ S P :=
  mem_coresComplement.2
    ⟨fun j hj ⟨_, e⟩ => (hd fun e' : i = j => hiS (e' ▸ hj)).notMem_of_mem_left
      (mem_range_self p) ⟨_, e⟩, fun hp => hP i _ hp (mem_range_self p)⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [ChartedSpace H M] in
/-- The complement of the core of one more tube is the complement of the cores of one more. -/
lemma mem_coreComplement_iff_mem_coresComplement {ι : Type*} [DecidableEq ι]
    {τ : ι → Circle × ℂ → M} {hτ : ∀ i, Continuous (τ i)} {S : Finset ι} {i : ι} {P : Finset M}
    {σ : Circle × ℂ → coresComplement τ hτ S P} (hσ : Continuous σ)
    (hσv : ∀ p, (σ p : M) = τ i p) (x : coresComplement τ hτ S P) :
    x ∈ SolidTorus.coreComplement σ ↔ (x : M) ∈ coresComplement τ hτ (insert i S) P := by
  rw [SolidTorus.mem_coreComplement hσ, mem_coresComplement, Finset.forall_mem_insert]
  refine ⟨fun hx => ⟨⟨?_, (mem_coresComplement.1 x.2).1⟩, (mem_coresComplement.1 x.2).2⟩,
    fun hx => ?_⟩
  · rintro ⟨z, e⟩
    exact hx ⟨z, Subtype.ext ((hσv _).trans e)⟩
  · rintro ⟨z, e⟩
    exact hx.1.1 ⟨z, (hσv _).symm.trans (congrArg Subtype.val e)⟩

/-- An open piece of an open piece is the open piece of the manifold with the same points. -/
lemma exists_inclusion (o : ManifoldOrientation I M) {R : Type*} [CommRing R] (A : Rˣ)
    {U W : TopologicalSpace.Opens M} {V : TopologicalSpace.Opens U}
    (h : ∀ x : U, x ∈ V ↔ (x : M) ∈ W) (hWU : W ≤ U) :
    ∃ (j : V → W) (hs : ContMDiff I I ∞ j) (hi : Injective j)
      (ho : IsOrientationPreserving ((o.restrict U).restrict V) (o.restrict W) j),
      (∀ x, (j x : M) = (x : U)) ∧ Bijective (SkeinModule.map R A hs hi ho) := by
  let j : V → W := fun x => ⟨x.1.1, (h x.1).1 x.2⟩
  have hvv : ContMDiff I I ∞ fun x : V => (x.1 : M) :=
    (contMDiff_subtype_val (I := I) (n := ∞)).comp (contMDiff_subtype_val (I := I) (n := ∞))
  have hjs : ContMDiff I I ∞ j := (ContMDiff.subtypeVal_comp_iff _ j).1 hvv
  have hji : Injective j := fun a b e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
  have hjo : IsOrientationPreserving ((o.restrict U).restrict V) (o.restrict W) j :=
    IsOrientationPreserving.codRestrict hvv
      (fun x => PreservesOrientationAt.comp (o.isOrientationPreserving_restrict U x.1)
        ((o.restrict U).isOrientationPreserving_restrict _ x)
        (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
        (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))) _ _
  exact ⟨j, hjs, hji, hjo, fun x => rfl, SkeinModule.bijective_map_of_surjective hjs hji hjo
    fun x => ⟨⟨⟨x.1, hWU x.2⟩, (h ⟨x.1, hWU x.2⟩).2 x.2⟩, rfl⟩⟩

/-- A shadow of a non-zero functional on the complement of finitely many points is in the support
of the manifold. -/
lemma mem_shadowSupport_of_coresComplement_empty (hE : Module.finrank ℝ E = 3) {ι : Type*}
    {τ : ι → Circle × ℂ → M} {hτ : ∀ i, Continuous (τ i)} {P : Finset M} {A : ℂˣ} {N : ℕ} {x₀ : M}
    {χ : FundamentalGroup M x₀ → ℂ}
    (hχ : χ ∈ CharacterVariety.characterVariety (FundamentalGroup M x₀))
    {ψ : SkeinModule (o.restrict (coresComplement τ hτ ∅ P)) ℂ A →ₗ[ℂ] ℂ} (hψ : ψ ≠ 0)
    (h : HasShadowAlong (Subtype.val : coresComplement τ hτ ∅ P → M) N χ ψ) :
    χ ∈ shadowSupport o A x₀ N := by
  let V := coresComplement τ hτ ∅ P
  have hV : range (Subtype.val : V → M) = (P : Set M)ᶜ := by
    rw [Subtype.range_coe]
    simp [V, coresComplement]
  have hVs := contMDiff_subtype_val (I := I) (M := M) (U := V) (n := ∞)
  let e := LinearEquiv.ofBijective
    (SkeinModule.map ℂ A hVs Subtype.val_injective (o.isOrientationPreserving_restrict V))
    (SkeinModule.bijective_map_of_range_eq_compl_finite hE hVs Subtype.val_injective _
      P.finite_toSet hV)
  refine ⟨hχ, ψ.comp e.symm.toLinearMap, fun h0 => hψ (LinearMap.ext fun u => ?_),
    HasShadowAlong.of_comp_map continuous_id hE hVs Subtype.val_injective
      (o.isOrientationPreserving_restrict V) P.finite_toSet hV ?_⟩
  · simpa [e] using LinearMap.congr_fun h0 (e u)
  · rw [show (ψ.comp e.symm.toLinearMap).comp (SkeinModule.map ℂ A hVs Subtype.val_injective
        (o.isOrientationPreserving_restrict V)) = ψ from
      LinearMap.ext fun u => congrArg ψ (e.symm_apply_apply u)]
    exact h

variable {A : ℂˣ} {N : ℕ} {x₀ : M} {χ : FundamentalGroup M x₀ → ℂ}

/-- The cores are filled one at a time. -/
theorem exists_hasShadowAlong_coresComplement_empty [PathConnectedSpace M] {ι : Type*}
    {τ : ι → Circle × ℂ → M} (hτ : ∀ i, ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ (τ i))
    (hi : ∀ i, Injective (τ i))
    (ho : ∀ i, IsOrientationPreserving SolidTorus.orientation o (τ i))
    (hd : Pairwise fun i j => Disjoint (range (τ i)) (range (τ j))) {P : Finset M}
    (hP : ∀ i, ∀ p ∈ P, p ∉ range (τ i)) (hN : Odd N) (h3 : 3 ≤ N)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * N))
    (hχ : χ ∈ CharacterVariety.characterVariety (FundamentalGroup M x₀))
    (hcore : ∀ i g, LoopRepresents (fun t : ℝ => τ i (Circle.exp (2 * Real.pi * t), 0)) g →
      χ g ^ 2 ≠ 4)
    (S : Finset ι)
    {φ : SkeinModule (o.restrict (coresComplement τ (fun i => (hτ i).continuous) S P)) ℂ A →ₗ[ℂ] ℂ}
    (hφ : φ ≠ 0) (h : HasShadowAlong (Subtype.val :
      coresComplement τ (fun i => (hτ i).continuous) S P → M) N χ φ) :
    ∃ ψ : SkeinModule (o.restrict (coresComplement τ (fun i => (hτ i).continuous) ∅ P)) ℂ A →ₗ[ℂ] ℂ,
      ψ ≠ 0 ∧ HasShadowAlong (Subtype.val :
        coresComplement τ (fun i => (hτ i).continuous) ∅ P → M) N χ ψ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨φ, hφ, h⟩
  | insert i S hiS ih =>
    let U := coresComplement τ (fun i => (hτ i).continuous) S P
    have hmem := apply_mem_coresComplement (hτ := fun i => (hτ i).continuous) hd hP hiS
    let τ' : Circle × ℂ → U := fun p => ⟨τ i p, hmem p⟩
    have hτ' : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ' :=
      (ContMDiff.subtypeVal_comp_iff _ τ').1 (hτ i)
    have hi' : Injective τ' := fun a b e => hi i (congrArg Subtype.val e :)
    have ho' : IsOrientationPreserving SolidTorus.orientation (o.restrict U) τ' :=
      IsOrientationPreserving.codRestrict (hτ i) (ho i) _ _
    -- the open piece inside the larger one is the smaller one
    obtain ⟨j, hjs, hji, hjo, hjv, hjb⟩ := exists_inclusion o A
      (mem_coreComplement_iff_mem_coresComplement hτ'.continuous fun _ => rfl)
      (fun x hx => mem_coresComplement.2 ⟨fun k hk => (mem_coresComplement.1 hx).1 k
        (Finset.mem_insert_of_mem hk), (mem_coresComplement.1 hx).2⟩)
    have hne : φ ∘ₗ SkeinModule.map ℂ A hjs hji hjo ≠ 0 := fun h0 => hφ <| LinearMap.ext fun x => by
      obtain ⟨y, rfl⟩ := hjb.2 x
      exact LinearMap.congr_fun h0 y
    have hc : Function.Periodic
        (fun t : ℝ => τ i (Circle.exp (2 * Real.pi * t), 0)) 1 := fun t => by
      simp [mul_add, Circle.exp_add, Circle.exp_two_pi]
    obtain ⟨g₀, hg₀⟩ := Skein.exists_loopRepresents
      ⟨_, (hτ i).continuous.comp (by fun_prop : Continuous fun t : ℝ =>
        ((Circle.exp (2 * Real.pi * t), 0) : Circle × ℂ))⟩ hc x₀
    obtain ⟨ψ, hψ, hψ'⟩ := exists_hasShadowAlong_of_coreComplement hτ' hi' ho' hN h3 hA
      continuous_subtype_val hχ hg₀ (hcore i g₀ hg₀) hne
      (by
        have := h.comp_map hjs hji hjo
        rwa [show (Subtype.val : _ → M) ∘ j = Subtype.val ∘ Subtype.val from funext hjv] at this)
    exact ih hψ hψ'

/-- A non-zero functional on the skein module of the complement of the cores of tubes and of
finitely many points, with a shadow that is not `± 2` at any core, puts the shadow in the support
of the manifold. -/
theorem mem_shadowSupport_of_fillings [PathConnectedSpace M] (hE : Module.finrank ℝ E = 3)
    {ι : Type*} [Fintype ι]
    {τ : ι → Circle × ℂ → M} (hτ : ∀ i, ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ (τ i))
    (hi : ∀ i, Injective (τ i))
    (ho : ∀ i, IsOrientationPreserving SolidTorus.orientation o (τ i))
    (hd : Pairwise fun i j => Disjoint (range (τ i)) (range (τ j))) {P : Finset M}
    (hP : ∀ i p, τ i p ∉ P) (hN : Odd N) (h3 : 3 ≤ N)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * N))
    (hχ : χ ∈ CharacterVariety.characterVariety (FundamentalGroup M x₀))
    (hcore : ∀ i g, LoopRepresents (fun t : ℝ => τ i (Circle.exp (2 * Real.pi * t), 0)) g →
      χ g ^ 2 ≠ 4)
    {W : TopologicalSpace.Opens M}
    (hW : (W : Set M) = ((⋃ i, range fun z : Circle => τ i (z, 0)) ∪ P)ᶜ)
    {φ : SkeinModule (o.restrict W) ℂ A →ₗ[ℂ] ℂ} (hφ : φ ≠ 0)
    (h : HasShadowAlong (Subtype.val : W → M) N χ φ) : χ ∈ shadowSupport o A x₀ N := by
  obtain rfl : W = coresComplement τ (fun i => (hτ i).continuous) Finset.univ P :=
    SetLike.coe_injective (hW.trans (by simp [coresComplement]))
  obtain ⟨ψ, hψ, hψ'⟩ := exists_hasShadowAlong_coresComplement_empty hτ hi ho hd
    (fun i p hp ⟨q, e⟩ => hP i q (e ▸ hp)) hN h3 hA hχ hcore _ hφ h
  exact mem_shadowSupport_of_coresComplement_empty hE hχ hψ hψ'

end Skein

end Canon

end
