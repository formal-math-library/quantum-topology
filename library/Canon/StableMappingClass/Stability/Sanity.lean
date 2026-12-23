/-
Tests for gluing on a surface and for extension of mapping classes by the identity.
-/
import Canon.StableMappingClass.Stability
import Canon.Lemmas.StableMappingClass.Examples.Annulus
import Canon.Lemmas.StableMappingClass.Examples.Hemisphere
import Canon.Lemmas.StableMappingClass.Gluing.Bicollar
import Canon.Lemmas.StableMappingClass.Gluing.Existence
import Canon.Lemmas.StableMappingClass.Gluing.InducedHom
import Canon.Surface.TorelliGroup
import Canon.Surface.TorelliGroup.Sanity
import Canon.Surface.MappingClassGroup.Sanity
import Canon.Surface.Basic.Witnesses.TypeUnique
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.Sum
import Canon.Lemmas.Surface.TypeCircle
import Canon.Lemmas.StableMappingClass.Gluing.Compatible
import Canon.Lemmas.StableMappingClass.Tower.SuffixStabiliser

/-!
# Tests for `StableMappingClass.IsGluingOn` and `StableMappingClass.IsExtensionHom`

* The sphere is obtained from a closed hemisphere by gluing on a disc, and the two meet in the
  bounding circle.  Beside a further hemisphere, whose circle stays a boundary circle, it is a
  gluing to one of two circles.  So is a longer cylinder over a shorter one, with connected source
  and target.  A surjective map, the reversed orientation, a fold, a punctured hemisphere, a
  summand with no circle glued and a half torus with both circles glued are not gluings.
* For a surface with connected boundary a gluing is an embedding off the boundary with a surface
  of the given type outside; then the two pieces meet exactly in the boundary of the old one and
  there is exactly one extension homomorphism, so the hemisphere in the sphere has one.
* For every genus a surface of type `(g + 1, 1)` is obtained from one of type `(g, 1)` by gluing
  on a torus with two circles, which is no disc.
* An extension homomorphism is unique; it is induced by the homomorphism of
  `Diff⁺(S; ∂)`, the diffeomorphisms that are the identity near the boundary, which extends them by
  the identity, and for a gluing along the boundary also by every diffeomorphism with a smooth
  extension.  Its value fixes what is outside and acts on `H₁` compatibly with the inclusion.
* The identity induces the identity, on the torus not the trivial map; the inclusion of a summand
  and of the empty surface have the expected homomorphisms; gluing a torus with two circles
  forgets nothing of the action on loops at the boundary.  A map that is no embedding and an
  inclusion that reverses the orientation induce none.
-/

namespace StableMappingClass.StabilitySanity

universe u

open Set Function CategoryTheory
open scoped Manifold ContDiff Topology

noncomputable section

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type u} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
  {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'}

/-- At most one homomorphism is induced along a given map. -/
theorem isExtensionHom_unique {e : S → S'}
    {φ ψ : Surface.Mod o (∅ : Set S) →* Surface.Mod o' (∅ : Set S')}
    (hφ : IsExtensionHom o o' e φ) (hψ : IsExtensionHom o o' e ψ) : φ = ψ := by
  ext x
  exact (hφ.2.2.2 x (ψ x)).2 ((hψ.2.2.2 x (ψ x)).1 rfl)

/-- The value at the class of a diffeomorphism that is the identity near the boundary is the class
of its extension. -/
theorem isExtensionHom_mk {e : S → S'}
    {φ : Surface.Mod o (∅ : Set S) →* Surface.Mod o' (∅ : Set S')}
    (hφ : IsExtensionHom o o' e φ) (f : Surface.diffeoGroup o (∅ : Set S))
    (f' : Surface.diffeoGroup o' (∅ : Set S'))
    (h₀ : ∀ b ∈ I.boundary S, ∀ᶠ p in 𝓝 b, (f : S ≃ₜ S) p = p)
    (h₁ : ∀ p : S, (f' : S' ≃ₜ S') (e p) = e ((f : S ≃ₜ S) p))
    (h₂ : ∀ q ∉ range e, (f' : S' ≃ₜ S') q = q) :
    φ (QuotientGroup.mk f) = QuotientGroup.mk f' :=
  (hφ.2.2.2 _ _).2 ⟨f, f', rfl, rfl, h₀, h₁, h₂⟩

/-- Every class has a representative that is the identity near the boundary, and its extension
represents the value and fixes the outside. -/
theorem isExtensionHom_exists_rep {e : S → S'}
    {φ : Surface.Mod o (∅ : Set S) →* Surface.Mod o' (∅ : Set S')}
    (hφ : IsExtensionHom o o' e φ) (x : Surface.Mod o (∅ : Set S)) :
    ∃ (f : Surface.diffeoGroup o (∅ : Set S)) (f' : Surface.diffeoGroup o' (∅ : Set S')),
      QuotientGroup.mk f = x ∧ QuotientGroup.mk f' = φ x ∧
        (∀ b ∈ I.boundary S, ∀ᶠ p in 𝓝 b, (f : S ≃ₜ S) p = p) ∧
        (f' : S' ≃ₜ S') ∘ e = e ∘ (f : S ≃ₜ S) ∧ EqOn (f' : S' ≃ₜ S') id (range e)ᶜ := by
  obtain ⟨f, f', hx, hy, h₀, h₁, h₂⟩ := (hφ.2.2.2 x (φ x)).1 rfl
  exact ⟨f, f', hx, hy, h₀, funext h₁, h₂⟩

/-- The induced homomorphism commutes with the map on first homology induced by the
inclusion. -/
theorem isExtensionHom_homology (e : C(S, S'))
    {φ : Surface.Mod o (∅ : Set S) →* Surface.Mod o' (∅ : Set S')}
    (hφ : IsExtensionHom o o' e φ) (x : Surface.Mod o (∅ : Set S)) :
    (Surface.torelliGroup.action o x).hom ≫ Surface.torelliGroup.homology.map (TopCat.ofHom e) =
      Surface.torelliGroup.homology.map (TopCat.ofHom e) ≫
        (Surface.torelliGroup.action o' (φ x)).hom := by
  obtain ⟨f, f', rfl, hy, -, h₁, -⟩ := isExtensionHom_exists_rep hφ x
  rw [← hy]
  change Surface.torelliGroup.homology.map _ ≫ _ = _ ≫ Surface.torelliGroup.homology.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  refine congrArg _ ?_
  ext p
  exact (congrFun h₁ p).symm

/-- A gluing leaves something out: no surjective map is one. -/
theorem not_isGluingOn_of_surjective {e : S → S'} (he : Surjective e) (g n : ℕ) :
    ¬ IsGluingOn o o' e g n := by
  intro h
  obtain ⟨⟨x, hx⟩⟩ := h.isOfType.nonempty
  rw [he.range_eq, compl_univ, closure_empty] at hx
  exact hx

/-- The boundary of the new surface is carried by the glued surface and by boundary circles of
the old one. -/
theorem boundary_subset_of_isGluingOn {e : S → S'} {g n : ℕ} (h : IsGluingOn o o' e g n) :
    I'.boundary S' ⊆ closure (range e)ᶜ ∪ e '' I.boundary S := fun q hq => by
  by_cases hqe : q ∈ range e
  · obtain ⟨p, rfl⟩ := hqe
    exact Or.inr
      (mem_image_of_mem e (mem_boundary_of_apply_mem_boundary h.contMDiff h.preserves hq))
  · exact Or.inl (subset_closure hqe)

/-- With one boundary circle this is gluing along the boundary: an embedding off the boundary of
the new surface with a surface of the given type outside. -/
theorem isGluingOn_iff_of_isConnected {e : S → S'} {g n : ℕ} (hc : IsConnected (I.boundary S)) :
    IsGluingOn o o' e g n ↔ Topology.IsClosedEmbedding e ∧ ContMDiff I I' ∞ e ∧
      o.Preserves o' e ∧ Disjoint (range e) (I'.boundary S') ∧
      Surface.IsOfType ↥(closure (range e)ᶜ) g n 0 :=
  isGluingOn_iff_disjoint hc

/-- Only one circle is glued: when the boundary is not connected, the image meets the boundary. -/
theorem not_disjoint_of_isGluingOn {e : S → S'} {g n : ℕ} (h : IsGluingOn o o' e g n)
    (hc : ¬ IsPreconnected (I.boundary S)) : ¬ Disjoint (range e) (I'.boundary S') := by
  intro hd
  obtain ⟨b, hb, hbC⟩ := h.2.2.2.2.1
  refine hc ?_
  have : I.boundary S = connectedComponentIn (I.boundary S) b := by
    rw [← hbC, sdiff_eq_left.2]
    exact disjoint_left.2 fun p _ hp => disjoint_left.1 hd ⟨p, rfl⟩ hp
  exact this ▸ isPreconnected_connectedComponentIn

/-- Only one type of surface is glued on. -/
theorem isGluingOn_type_unique {e : S → S'} {g n g' n' : ℕ} (h : IsGluingOn o o' e g n)
    (h' : IsGluingOn o o' e g' n') : g = g' ∧ n = n' :=
  let h'' := h.isOfType.type_unique h'.isOfType
  ⟨h''.1, h''.2.1⟩

/-- Along the identity of a manifold without boundary the induced homomorphism is the identity. -/
theorem isExtensionHom_id_iff [BoundarylessManifold I S]
    (φ : Surface.Mod o (∅ : Set S) →* Surface.Mod o (∅ : Set S)) :
    IsExtensionHom o o id φ ↔ φ = MonoidHom.id _ := by
  have h : IsExtensionHom o o id (MonoidHom.id (Surface.Mod o (∅ : Set S))) := by
    refine ⟨Topology.IsClosedEmbedding.id, contMDiff_id, Manifold.Orientation.Preserves.id o,
      fun x y => ⟨?_, ?_⟩⟩
    · rintro rfl
      obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
      exact ⟨f, f, rfl, rfl,
        fun b hb => absurd hb (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty]),
        fun _ => rfl, fun q hq => absurd ⟨q, rfl⟩ hq⟩
    · rintro ⟨f, f', rfl, rfl, -, h₁, -⟩
      exact congrArg QuotientGroup.mk (Subtype.ext (Homeomorph.ext fun p => (h₁ p).symm))
  exact ⟨fun h' => isExtensionHom_unique h' h, fun e => e ▸ h⟩

end General

/-- On the torus the trivial homomorphism is not induced by the identity. -/
theorem not_isExtensionHom_one_torus :
    ¬ IsExtensionHom Surface.torusOrientation Surface.torusOrientation id
      (1 : Surface.Mod Surface.torusOrientation (∅ : Set (Circle × Circle)) →*
        Surface.Mod Surface.torusOrientation (∅ : Set (Circle × Circle))) := by
  obtain ⟨a, ha⟩ := Surface.MappingClassGroupSanity.exists_not_isOfFinOrder_mod_torus
  intro h
  have := DFunLike.congr_fun ((isExtensionHom_id_iff _).1 h) a
  simp only [MonoidHom.one_apply, MonoidHom.id_apply] at this
  exact ha (this ▸ IsOfFinOrder.one)

/-- Extending by the identity does not kill a twist: along the inclusion of one of two tori the
image of the Dehn twist moves the first homology. -/
theorem isExtensionHom_inl_torus_twist
    {φ : Surface.Mod Surface.torusOrientation (∅ : Set (Circle × Circle)) →*
      Surface.Mod (Surface.torusOrientation.sum Surface.torusOrientation)
        (∅ : Set ((Circle × Circle) ⊕ (Circle × Circle)))}
    (hφ : IsExtensionHom Surface.torusOrientation
      (Surface.torusOrientation.sum Surface.torusOrientation) Sum.inl φ) :
    φ (_root_.Torus.modHom Surface.torusOrientation _root_.Torus.twistMatrix) ∉
      Surface.torelliGroup (Surface.torusOrientation.sum Surface.torusOrientation) := by
  intro h
  set x := _root_.Torus.modHom Surface.torusOrientation _root_.Torus.twistMatrix with hx
  set ι : C(Circle × Circle, (Circle × Circle) ⊕ (Circle × Circle)) :=
    ⟨Sum.inl, continuous_inl⟩
  have hc := isExtensionHom_homology ι hφ x
  rw [MonoidHom.mem_ker.1 h] at hc
  let r : C((Circle × Circle) ⊕ (Circle × Circle), Circle × Circle) :=
    ⟨Sum.elim id id, continuous_id.sumElim continuous_id⟩
  have hr := congrArg (· ≫ Surface.torelliGroup.homology.map (TopCat.ofHom r)) hc
  have hid : TopCat.ofHom ι ≫ TopCat.ofHom r = 𝟙 _ := rfl
  simp only [Category.assoc] at hr
  erw [Category.id_comp] at hr
  rw [← Functor.map_comp, hid] at hr
  erw [CategoryTheory.Functor.map_id, Category.comp_id] at hr
  exact (Surface.TorelliGroupSanity.modHom_twistMatrix_pow_notMem_torelliGroup
    Surface.torusOrientation one_ne_zero) (by rw [pow_one, ← hx]; exact Iso.ext hr)

section Sum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {T : Type u} [TopologicalSpace T] [ChartedSpace H T] [IsManifold I ∞ T]
  (o : Manifold.Orientation I S) (oT : Manifold.Orientation I T)

/-- The extension of a diffeomorphism of a summand by the identity of the other. -/
theorem sumCongr_mem (f : Surface.diffeoGroup o (∅ : Set S)) :
    (f : S ≃ₜ S).sumCongr (Homeomorph.refl T) ∈
      Surface.diffeoGroup (o.sum oT) (∅ : Set (S ⊕ T)) := by
  obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, -⟩ := f.2
  refine ⟨⟨⟨h1.sumMap contMDiff_id, h2.sumMap contMDiff_id,
    h3.sumMap (Manifold.Orientation.Preserves.id oT)⟩, ?_⟩, Set.image_empty _⟩
  rintro (p | p) hp
  · rw [ModelWithCorners.boundary_disjointUnion] at hp
    obtain ⟨q, hq, hqp⟩ | ⟨q, -, hqp⟩ := hp <;> cases hqp
    exact congrArg Sum.inl (h4 _ hq)
  · rfl

/-- Along the inclusion of a summand without boundary, classes extend by the identity of the other
summand. -/
theorem exists_isExtensionHom_inl [BoundarylessManifold I S] :
    ∃ φ, IsExtensionHom o (o.sum oT) Sum.inl φ ∧
      ∀ f, φ (QuotientGroup.mk f) = QuotientGroup.mk ⟨_, sumCongr_mem o oT f⟩ := by
  let Φ : Surface.diffeoGroup o (∅ : Set S) →* Surface.Mod (o.sum oT) (∅ : Set (S ⊕ T)) :=
    MonoidHom.mk' (fun f => QuotientGroup.mk ⟨_, sumCongr_mem o oT f⟩) fun f g =>
      congrArg QuotientGroup.mk (Subtype.ext (Homeomorph.ext fun p => by cases p <;> rfl))
  have hΦ : Surface.smoothIsotopicToOne o (∅ : Set S) ≤ Φ.ker := by
    rintro f ⟨F, hF, hs, hF0, hF1⟩
    refine (QuotientGroup.eq_one_iff _).2
      ⟨fun t => (F t).sumCongr (Homeomorph.refl T), fun t => sumCongr_mem o oT ⟨F t, hF t⟩, ?_,
        ?_, ?_⟩
    · have h := (hs.sumMap (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := I) (M := ℝ) (N := T))).comp
        (Diffeomorph.prodSumDistrib (I := I) (J := 𝓘(ℝ, ℝ)) (P := ℝ) (M := S) (M' := T)
          (n := ∞)).contMDiff
      refine h.congr ?_
      rintro ⟨t, p | p⟩ <;> rfl
    · exact Homeomorph.ext fun p => by cases p <;> simp [hF0]
    · exact Homeomorph.ext fun p => by cases p <;> simp [hF1] <;> rfl
  refine ⟨QuotientGroup.lift _ Φ hΦ, ⟨Topology.IsClosedEmbedding.inl, ContMDiff.inl,
    Manifold.Orientation.preserves_inl o oT, fun x y => ⟨?_, ?_⟩⟩, fun f => rfl⟩
  · rintro rfl
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
    refine ⟨f, ⟨_, sumCongr_mem o oT f⟩, rfl, rfl,
      fun b hb => absurd hb (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty]),
      fun p => rfl, ?_⟩
    rintro (p | p) hp
    · exact absurd ⟨p, rfl⟩ hp
    · rfl
  · rintro ⟨f, f', rfl, rfl, -, h₁, h₂⟩
    refine congrArg QuotientGroup.mk (Subtype.ext (Homeomorph.ext ?_))
    rintro (p | p)
    · exact (h₁ p).symm
    · exact (h₂ _ fun ⟨q, hq⟩ => Sum.inl_ne_inr hq).symm

/-- Extending from the empty surface gives only the trivial class. -/
theorem isExtensionHom_empty [IsEmpty T] (e : T → S) :
    IsExtensionHom oT o e (1 : Surface.Mod oT (∅ : Set T) →* Surface.Mod o (∅ : Set S)) := by
  have hc : Continuous e := continuous_of_discreteTopology
  refine ⟨.of_continuous_injective_isClosedMap hc (fun a => isEmptyElim a)
    (fun A _ => by simp [eq_empty_of_isEmpty A]), fun p => isEmptyElim p,
    Manifold.Orientation.preserves_of_isEmpty _ _ _, fun x y => ⟨?_, ?_⟩⟩
  · rintro rfl
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨f, 1, rfl, rfl, fun b => isEmptyElim b, fun p => isEmptyElim p, fun _ _ => rfl⟩
  · rintro ⟨f, f', rfl, rfl, -, -, h₂⟩
    have : f' = 1 := Subtype.ext (Homeomorph.ext fun p => h₂ p fun ⟨q, _⟩ => isEmptyElim q)
    simp [this]

end Sum

/-- A map that is no embedding induces nothing: two planes sent to two points. -/
theorem not_isExtensionHom_two_points
    (w' : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
    (w : Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ)))
    (φ : Surface.Mod ((Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w).sum
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w)) (∅ : Set (ℂ ⊕ ℂ)) →*
      Surface.Mod (Manifold.Orientation.ofModel (𝓡∂ 2) w') (∅ : Set (EuclideanHalfSpace 2))) :
    ¬ IsExtensionHom ((Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w).sum
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w)) (Manifold.Orientation.ofModel (𝓡∂ 2) w')
      (fun p => if p.isLeft then (⟨0, le_refl _⟩ : EuclideanHalfSpace 2)
        else ⟨EuclideanSpace.single 1 1, by simp⟩) φ :=
  fun h => zero_ne_one (α := ℂ) (Sum.inl_injective (h.1.injective (a₁ := Sum.inl 0)
    (a₂ := Sum.inl 1) rfl))

/-- The inclusion keeps the orientation: the identity of the half-plane, read from the reversed
orientation, induces nothing. -/
theorem not_isExtensionHom_reversed
    (w : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
    (φ : Surface.Mod (-Manifold.Orientation.ofModel (𝓡∂ 2) w) (∅ : Set (EuclideanHalfSpace 2)) →*
      Surface.Mod (Manifold.Orientation.ofModel (𝓡∂ 2) w) (∅ : Set (EuclideanHalfSpace 2))) :
    ¬ IsExtensionHom (-Manifold.Orientation.ofModel (𝓡∂ 2) w)
      (Manifold.Orientation.ofModel (𝓡∂ 2) w) id φ := by
  intro h
  have := h.2.2.1.eq_left (Manifold.Orientation.Preserves.id _)
  exact Module.Ray.ne_neg_self w
    (congrArg (fun o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2) =>
      o.toFun ⟨0, le_refl _⟩) this).symm

section Gluing

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H'}
  {S' : Type} [TopologicalSpace S'] [T2Space S'] [CompactSpace S'] [ChartedSpace H' S']
  [IsManifold I' ∞ S']
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation I' S'} {e : S → S'}

omit [Nonempty S] [CompactSpace S'] in
/-- A gluing of compact surfaces induces exactly one extension
homomorphism. -/
theorem existsUnique_isExtensionHom_of_isGluingOn {g n : ℕ} (h : IsGluingOn o o' e g n) :
    ∃! φ : Surface.Mod o (∅ : Set S) →* Surface.Mod o' (∅ : Set S'),
      IsExtensionHom o o' e φ :=
  h.existsUnique_isExtensionHom

omit [Nonempty S] [CompactSpace S'] in
/-- It is what the inclusion `Diff⁺(S; ∂) → Diff⁺(S'; ∂)`, extension by the identity of the
diffeomorphisms that are the identity near the boundary, induces on mapping classes. -/
theorem isExtensionHom_iff_extendHom (hcl : Topology.IsClosedEmbedding e)
    (hes : ContMDiff (𝓡∂ 2) I' ∞ e) (heo : o.Preserves o' e)
    (φ : Surface.Mod o (∅ : Set S) →* Surface.Mod o' (∅ : Set S')) :
    IsExtensionHom o o' e φ ↔ ∀ k : nearFixing o,
      φ (QuotientGroup.mk ⟨k, nearFixing_le k.2⟩) = QuotientGroup.mk
        (extendHom hes hcl.injective (bijective_mfderiv_of_preserves heo) heo k) := by
  obtain ⟨ψ, hψ, -⟩ := existsUnique_isExtensionHom hcl hes heo
  refine ⟨fun hφ k => hφ.apply_mk hes hcl.injective heo k, fun hφ => ?_⟩
  suffices φ = ψ from this ▸ hψ
  refine MonoidHom.ext fun x => ?_
  obtain ⟨k, rfl⟩ := exists_mem_nearFixing_mk_eq x
  exact (hφ k).trans (hψ.apply_mk hes hcl.injective heo k).symm

/-- For a gluing along a connected boundary any representatives with a smooth extension by the
identity may be used, those that only fix the boundary pointwise too. -/
theorem isExtensionHom_iff_extendable {g n : ℕ} (h : IsGluingOn o o' e g n)
    (hc : IsPreconnected ((𝓡∂ 2).boundary S))
    (φ : Surface.Mod o (∅ : Set S) →* Surface.Mod o' (∅ : Set S')) :
    IsExtensionHom o o' e φ ↔
      ∀ (x : Surface.Mod o (∅ : Set S)) (y : Surface.Mod o' (∅ : Set S')), φ x = y ↔
        ∃ (f : Surface.diffeoGroup o (∅ : Set S)) (f' : Surface.diffeoGroup o' (∅ : Set S')),
          QuotientGroup.mk f = x ∧ QuotientGroup.mk f' = y ∧
            (∀ p : S, (f' : S' ≃ₜ S') (e p) = e ((f : S ≃ₜ S) p)) ∧
            ∀ q ∉ range e, (f' : S' ≃ₜ S') q = q := by
  obtain ⟨ψ, hψ, -⟩ := h.existsUnique_isExtensionHom
  constructor
  · intro hφ x y
    constructor
    · intro hxy
      obtain ⟨f, f', hf, hf', -, h₁, h₂⟩ := (hφ.2.2.2 x y).1 hxy
      exact ⟨f, f', hf, hf', h₁, h₂⟩
    · rintro ⟨f, f', rfl, rfl, h₁, h₂⟩
      exact hφ.apply_mk_of_extends (h.disjoint_range_boundary hc) f f' h₁ h₂
  · intro hφ
    suffices φ = ψ from this ▸ hψ
    refine MonoidHom.ext fun x => ?_
    obtain ⟨f, f', hf, hf', -, h₁, h₂⟩ := (hψ.2.2.2 x (ψ x)).1 rfl
    exact (hφ x (ψ x)).2 ⟨f, f', hf, hf', h₁, h₂⟩

omit [T2Space S] [Nonempty S] in
/-- The two pieces of a gluing along a connected boundary meet exactly in that boundary. -/
theorem range_inter_closure_of_isGluingOn {g n : ℕ} (h : IsGluingOn o o' e g n)
    (hc : IsPreconnected ((𝓡∂ 2).boundary S)) :
    range e ∩ closure (range e)ᶜ = e '' (𝓡∂ 2).boundary S :=
  range_inter_closure_compl h.isClosedEmbedding h.contMDiff h.preserves
    (h.disjoint_range_boundary hc)

end Gluing

/-- For every genus there is a surface of type `(g + 1, 1)` obtained from one of type `(g, 1)` by
gluing on a torus with two boundary circles; that glued piece is no disc, and the gluing induces
exactly one homomorphism of mapping class groups. -/
theorem exists_isGluingOn_torus_two_circles (g : ℕ) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (o : Manifold.Orientation (𝓡∂ 2) S) (S₁ : Type)
      (_ : TopologicalSpace S₁) (_ : ChartedSpace (EuclideanHalfSpace 2) S₁)
      (_ : IsManifold (𝓡∂ 2) ∞ S₁) (o₁ : Manifold.Orientation (𝓡∂ 2) S₁) (e : S → S₁),
      Surface.IsOfType S g 1 0 ∧ Surface.IsOfType S₁ (g + 1) 1 0 ∧
        IsGluingOn o o₁ e 1 2 ∧ ¬ IsGluingOn o o₁ e 0 1 ∧ ∃! φ, IsExtensionHom o o₁ e φ := by
  obtain ⟨W, -, hW⟩ := exists_isOfType_one_circle g
  obtain ⟨X, -, hX⟩ := exists_isOfType_one_circle (g + 1)
  obtain ⟨e, he⟩ := exists_isGluingOn_torus W.orientation X.orientation hW hX
  exact ⟨W.carrier, inferInstance, inferInstance, inferInstance, W.orientation, X.carrier,
    inferInstance, inferInstance, inferInstance, X.orientation, e, hW, hX, he,
    fun h => absurd (isGluingOn_type_unique he h).1 (by simp),
    existsUnique_isExtensionHom_of_isGluingOn he⟩

/-- Gluing a torus with two circles on a surface with one circle forgets nothing of the action
on loops at the boundary, which for genus at least two determines the mapping class: classes with
the same image act equally on them. -/
theorem isExtensionHom_torus_boundaryAction {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {S₁ : Type}
    [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁] [IsManifold (𝓡∂ 2) ∞ S₁]
    {o : Manifold.Orientation (𝓡∂ 2) S} {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {g : ℕ}
    (hS : Surface.IsOfType S g 1 0) (hS₁ : Surface.IsOfType S₁ (g + 1) 1 0)
    (c : C(Circle, S)) (hci : Injective c) (hc : range c = (𝓡∂ 2).boundary S)
    (c' : C(Circle, S₁)) (hci' : Injective c') (hc' : range c' = (𝓡∂ 2).boundary S₁)
    {e : S → S₁} (he : IsGluingOn o o₁ e 1 2)
    {φ : Surface.Mod o (∅ : Set S) →* Surface.Mod o₁ (∅ : Set S₁)}
    (hφ : IsExtensionHom o o₁ e φ) {x y : Surface.Mod o (∅ : Set S)} (hxy : φ x = φ y) :
    boundaryAction (hc.subset (mem_range_self 1)) x =
      boundaryAction (hc.subset (mem_range_self 1)) y := by
  obtain ⟨μ, μ', ε, -, -, hcomm⟩ := exists_markedAction_extension hS hS₁ he c hci hc c' hci' hc'
  refine (MulAut.congr μ).injective (MulEquiv.ext fun a =>
    Tower.incl_castLE_injective (hle := Nat.le_add_right g 1) ?_)
  have h := DFunLike.congr_fun ((hcomm φ hφ x).symm.trans
    ((congrArg _ hxy).trans (hcomm φ hφ y)))
      (Handles.incl (Fin.castLEOrderEmb (Nat.le_add_right g 1)) a)
  rwa [Handles.ext_incl, Handles.ext_incl] at h

section TwoEnds

open StableMappingClass.Annulus

/-- A collar glued to the upper one of the two circles of an annulus: source and target are
connected, and the lower circle stays in the boundary. -/
theorem isGluingOn_cylinder_extended :
    ¬ IsPreconnected (model.boundary Ann) ∧
      IsGluingOn (Annulus.orientation.comap collar (contMDiff_collar.of_le (by simp))
        bijective_mfderiv_collar) Annulus.orientation collar 0 2 :=
  ⟨not_isPreconnected_boundary, isClosedEmbedding_collar, contMDiff_collar,
    fun p => (bijective_mfderiv_collar p).injective,
    Manifold.Orientation.preserves_comap _ _ _ _,
    ⟨(1, 1), mem_boundary.2 (Or.inr rfl), boundary_sdiff_preimage_collar⟩, isOfType_collar⟩

/-- A gluing is along one circle only: the half torus, outside which an annulus joins both of its
circles, is glued to nothing of any type. -/
theorem not_isGluingOn_half_torus (g n : ℕ) :
    ¬ IsGluingOn Annulus.orientation Surface.torusOrientation band g n := fun h =>
  not_disjoint_of_isGluingOn h not_isPreconnected_boundary
    (disjoint_range_boundary_of_boundaryless band)

end TwoEnds

section Hemisphere

open SeifertSurface.Hemisphere SeifertSurface.Equator StableMappingClass.Hemisphere

local instance : ChartedSpace (EuclideanHalfSpace 2) Hemi := hemiChartedSpace
local instance : IsManifold (𝓡∂ 2) ∞ Hemi := hemiIsManifold
local instance : CompactSpace Hemi := hemiCompactSpace
local instance : ChartedSpace (EuclideanHalfSpace 2) Sphere2 := sphereChartedSpace
local instance : IsManifold (𝓡∂ 2) ∞ Sphere2 := sphereIsManifold
local instance : CompactSpace Sphere2 := sphereCompactSpace

/-- The sphere is the hemisphere with a disc glued on. -/
theorem isGluingOn_hemisphere :
    IsGluingOn hemiOrientation sphereOrientation incl 0 1 :=
  isGluingOn_of_disjoint
    ((continuous_subtype_val.subtype_mk _).isClosedEmbedding fun p q h =>
      Subtype.ext (congrArg (fun r : Sphere2 => r.1) h))
    contMDiff_incl (Manifold.Orientation.preserves_comap _ _ _ _) isConnected_boundary_hemi
    (by rw [boundary_sphere]; exact disjoint_empty _)
    (isOfType_lower.of_homeomorph (Homeomorph.setCongr closure_compl_range_incl.symm))

/-- The hemisphere in the sphere induces exactly one extension homomorphism. -/
theorem existsUnique_isExtensionHom_hemisphere :
    ∃! φ : Surface.Mod hemiOrientation (∅ : Set Hemi) →*
        Surface.Mod sphereOrientation (∅ : Set Sphere2),
      IsExtensionHom hemiOrientation sphereOrientation incl φ :=
  existsUnique_isExtensionHom_of_isGluingOn isGluingOn_hemisphere

/-- Hemisphere and disc meet in the boundary circle. -/
theorem range_inter_closure_eq_image_boundary :
    range incl ∩ closure (range incl)ᶜ = incl '' (𝓡∂ 2).boundary Hemi := by
  rw [closure_compl_range_incl, range_incl, boundary_hemi]
  ext p
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨p.1, p.2, h1⟩, le_antisymm (α := ℝ) h2 h1, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.2.2, le_of_eq (α := ℝ) hq⟩

/-- The glued disc is no surface of genus one with two circles. -/
theorem not_isGluingOn_hemisphere_torus :
    ¬ IsGluingOn hemiOrientation sphereOrientation incl 1 2 := fun h =>
  absurd (isGluingOn_type_unique isGluingOn_hemisphere h).1 (by simp)

/-- Gluing preserves the orientation: the reversed hemisphere is not glued. -/
theorem not_isGluingOn_reversed :
    ¬ IsGluingOn (-hemiOrientation) sphereOrientation incl 0 1 := by
  rintro ⟨-, -, -, h, -, -⟩
  have := h.eq_left (Manifold.Orientation.preserves_comap sphereOrientation incl
    (contMDiff_incl.of_le (by simp)) bijective_mfderiv_incl)
  exact Module.Ray.ne_neg_self (hemiOrientation.toFun ptOne)
    (congrArg (fun o : Manifold.Orientation (𝓡∂ 2) Hemi => o.toFun ptOne) this).symm

/-- A disc glued to one of two circles: two hemispheres in the sphere and a hemisphere, whose
circle stays a boundary circle. -/
theorem isGluingOn_hemisphere_sum :
    IsGluingOn (hemiOrientation.sum hemiOrientation) (sphereOrientation.sum hemiOrientation)
      (Sum.map incl id : Hemi ⊕ Hemi → Sphere2 ⊕ Hemi) 0 1 := by
  have hp : (hemiOrientation.sum hemiOrientation).Preserves (sphereOrientation.sum hemiOrientation)
      (Sum.map incl id) :=
    (Manifold.Orientation.preserves_comap _ _ _ _).sumMap (Manifold.Orientation.Preserves.id _)
  refine ⟨?_, contMDiff_incl.sumMap contMDiff_id, injective_mfderiv_of_preserves hp, hp,
    ⟨_, ?_, glued_sumMap (mapsTo_id _)⟩, isOfType_sumMap surjective_id⟩
  · exact (contMDiff_incl.continuous.sumMap continuous_id).isClosedEmbedding
      (Injective.sumMap (fun p q h => Subtype.ext (congrArg (fun r : Sphere2 => r.1) h))
        injective_id)
  · rw [ModelWithCorners.boundary_disjointUnion]
    exact Or.inl (mem_image_of_mem _ ptOne_mem_boundary)

/-- A fold of two kept hemispheres onto one is not an embedding, hence no gluing. -/
theorem not_isGluingOn_fold :
    ¬ IsGluingOn (hemiOrientation.sum (hemiOrientation.sum hemiOrientation))
      (sphereOrientation.sum hemiOrientation)
      (Sum.map incl (Sum.elim id id) : Hemi ⊕ (Hemi ⊕ Hemi) → Sphere2 ⊕ Hemi) 0 1 := fun h =>
  Sum.inl_ne_inr (Sum.inr_injective (h.isClosedEmbedding.injective
    (a₁ := Sum.inr (Sum.inl ptOne)) (a₂ := Sum.inr (Sum.inr ptOne)) rfl))

/-- Some circle must be glued: the inclusion of a summand glues none. -/
theorem not_isGluingOn_inl :
    ¬ IsGluingOn hemiOrientation (hemiOrientation.sum hemiOrientation)
      (Sum.inl : Hemi → Hemi ⊕ Hemi) 0 1 := by
  intro h
  refine disjoint_left.1 (h.disjoint_range_boundary isConnected_boundary_hemi.2) ⟨ptOne, rfl⟩ ?_
  rw [ModelWithCorners.boundary_disjointUnion]
  exact Or.inl ⟨_, ptOne_mem_boundary, rfl⟩

/-- The image must be closed: a hemisphere without a point of its circle is not glued to a
disc. -/
theorem not_isGluingOn_punctured :
    ¬ IsGluingOn (hemiOrientation.restrictOpens punctured) sphereOrientation
      (incl ∘ (Subtype.val : punctured → Hemi)) 0 1 := fun h =>
  not_isClosed_range_punctured h.isClosedEmbedding.isClosed_range

end Hemisphere

end

end StableMappingClass.StabilitySanity
