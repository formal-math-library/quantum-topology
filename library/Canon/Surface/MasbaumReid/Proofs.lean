/-
Proofs about finite quotients of finite-index subgroups of mapping class groups.
-/
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.Surface.StandardGroup
import Canon.Lemmas.Surface.SurfaceGroupInvolved.HandleSlide
import Canon.Lemmas.Surface.SurfaceGroupInvolved.Prym
import Canon.Surface.DehnNielsenBaer.Proofs
import Canon.Surface.MasbaumReid.Statements

/-!
# Finite groups involved in mapping class groups: proof

Every finite group is involved in the outer automorphism group of the fundamental group of a
closed surface of positive genus, and therefore in the image of the mapping class group, which
has at most two cosets there.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-- Every finite group is involved in the outer automorphisms of a group isomorphic to a surface
group of positive genus. -/
private theorem isInvolved_outerMulAut {π : Type*} [Group π] {g : ℕ} (hg : 1 ≤ g)
    (e : surfaceGroup g ≃* π) (F : Type*) [Group F] [Finite F] :
    Group.IsInvolved F (OuterMulAut π) := by
  obtain ⟨n, i, p, r, hi, hgen⟩ := Group.exists_injective_two_generated F
  refine Group.IsInvolved.of_injective hi ?_
  obtain ⟨H, f, hH, hN, hf, hker⟩ : ∃ (H : Subgroup (MulAut (surfaceGroup g)))
      (f : H →* Equiv.Perm (Fin n)), H.FiniteIndex ∧
      (MulAut.conj : surfaceGroup g →* _).range ≤ H ∧ Function.Surjective f ∧
      ∀ x : H, (x : MulAut _) ∈ (MulAut.conj : surfaceGroup g →* _).range → f x = 1 := by
    rcases le_or_gt 3 g with h | h
    · obtain ⟨m, rfl⟩ : ∃ m, g = m + 3 := ⟨g - 3, by omega⟩
      exact surfaceGroup.exists_finiteIndex_surjective_of_three_le hgen m
    · obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
      exact surfaceGroup.exists_finiteIndex_surjective_of_le_two hgen (by omega)
  let c : MulAut π →* MulAut (surfaceGroup g) := (MulAut.congr e.symm).toMonoidHom
  have hc : Function.Surjective c := (MulAut.congr e.symm).surjective
  have hconj : ∀ w : π, c (MulAut.conj w) = MulAut.conj (e.symm w) := fun w =>
    MulEquiv.ext fun y => by simp [c, MulAut.congr]
  refine Group.IsInvolved.quotient _ (H := H.comap c) ⟨?_⟩ ?_
    (f := f.comp (c.subgroupComap H)) (hf.comp ?_) ?_
  · rw [Subgroup.index_comap_of_surjective H hc]
    exact hH.index_ne_zero
  · rintro _ ⟨w, rfl⟩
    rw [Subgroup.mem_comap, hconj]
    exact hN ⟨_, rfl⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hc y
    exact ⟨⟨x, hy⟩, rfl⟩
  · rintro ⟨x, hx⟩ ⟨w, rfl⟩
    exact hker _ ⟨e.symm w, (hconj w).symm⟩

/-- The fundamental group of a closed surface, loops multiplied in the order of concatenation, is
the surface group. -/
private theorem nonempty_surfaceGroup_mulEquiv {T : Type*} [TopologicalSpace T] {g : ℕ}
    (hT : IsOfType T g 0 0) (x : T) :
    Nonempty (surfaceGroup g ≃* FundamentalGroup.Concat T x) := by
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := hT
  obtain rfl := Finset.card_eq_zero.1 hP
  let e' : T ≃ₜ standard g :=
    e.trans ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _))
  obtain ⟨f⟩ := nonempty_fundamentalGroup_standard_mulEquiv g (e' x)
  exact ⟨((MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective e' x)).trans f).symm
    |>.trans (MulEquiv.inv' (FundamentalGroup T x))⟩

/-- **Theorem of Masbaum and Reid**: every finite group is involved in the mapping class group
of a closed oriented surface of positive genus.

Route: not by quantum representations as in Masbaum–Reid: neither their integrality (Gilmer and
Masbaum), nor their density (Larsen and Wang), nor strong approximation (Weisfeiler, Nori) is used.
The group is embedded in a finite group with two generators, which is involved in the outer
automorphisms of the surface group: from genus three on through handle slides on the homomorphisms
to that group (`Surface.surfaceGroup.exists_finiteIndex_surjective_of_three_le`), in genus one and
two through the lattice of twisted cocycles and the modular group
(`Surface.surfaceGroup.exists_finiteIndex_surjective_of_le_two`). The mapping class group maps with
at most two cosets there, as the Dehn–Nielsen–Baer homomorphism is onto
(`Surface.toOuterMulAut_surjective_proved`) and a homeomorphism preserves or reverses orientation
(`Manifold.Orientation.homeomorphPreserves_or_neg`). -/
theorem isInvolved_homeoMod_of_finite_proved
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ} (hg : 1 ≤ g) (Sg : ClosedOriented S g)
    (F : Type*) [Group F] [Finite F] :
    Group.IsInvolved F (HomeoMod Sg.orientation (∅ : Set S)) := by
  have := Sg.isOfType.pathConnectedSpace
  have := Sg.isOfType.connectedSpace
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  obtain ⟨e⟩ := nonempty_surfaceGroup_mulEquiv Sg.isOfType x
  let ι : HomeoMod Sg.orientation (∅ : Set S) →* Homeomorph.MappingClassGroup S :=
    QuotientGroup.map _ _ (Subgroup.inclusion le_top) fun f hf =>
      Homeomorph.mem_isotopicToOne.2 <| by
      obtain ⟨G, h0, h1, hG⟩ := Homeomorph.isotopicThrough_iff.1 hf
      exact Homeomorph.isotopicThrough_iff.2
        ⟨G, h0, h1, fun t => (hG t).imp fun k hk => ⟨Subgroup.mem_top k, hk.2⟩⟩
  let Ψ := (Homeomorph.MappingClassGroup.toOuterMulAut x).comp ι
  refine Group.IsInvolved.of_range Ψ
    (Group.IsInvolved.of_prod (fun c d hc hd => ?_) (isInvolved_outerMulAut hg e (F × F)))
  have hint : ∀ y : S, (𝓡 2).IsInteriorPoint y := fun y => BoundarylessManifold.isInteriorPoint
  have hbd : (𝓡 2).boundary S = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  have hmem : ∀ f : S ≃ₜ S, Sg.orientation.HomeomorphPreserves Sg.orientation f →
      Homeomorph.MappingClassGroup.toOuterMulAut x (Homeomorph.MappingClassGroup.mk f) ∈
        Ψ.range := fun f hf =>
    ⟨HomeoMod.mk ⟨f, hf, fun y hy => absurd hy (by simp [hbd]), Set.image_empty _⟩, rfl⟩
  have hsurj := (toOuterMulAut_surjective_proved hg Sg.isOfType x).2.2
  have hneg : ∀ u, u ∉ Ψ.range → ∃ f : S ≃ₜ S,
      Sg.orientation.HomeomorphPreserves (-Sg.orientation) f ∧
      Homeomorph.MappingClassGroup.toOuterMulAut x (Homeomorph.MappingClassGroup.mk f) = u := by
    intro u hu
    obtain ⟨v, rfl⟩ := hsurj u
    obtain ⟨⟨f, hf⟩, rfl⟩ := QuotientGroup.mk_surjective v
    exact ⟨f, (Sg.orientation.homeomorphPreserves_or_neg Sg.orientation f).resolve_left
      fun h => hu (hmem f h), rfl⟩
  obtain ⟨f, hf, rfl⟩ := hneg c hc
  obtain ⟨f', hf', rfl⟩ := hneg d hd
  rw [← map_inv, ← map_mul]
  exact hmem (f⁻¹ * f') (hf'.trans_of_isInteriorPoint
    (hf.symm_of_isInteriorPoint fun y _ => hint _) fun y _ => hint _)

end Surface
