/-
Tests of the maps of skein modules of arcs and links that embeddings of surfaces induce.
-/
import Canon.Published2.RogerYang.Map
import Canon.Published2.RogerYang.LinkImage.Sanity
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Skein.RogerYang.Sanity

/-!
# Tests of the induced maps of skein modules of arcs and links

* The maps are functorial on classes and on skein modules, and a diffeomorphism induces an
  isomorphism of skein modules.
* Embeddings joined by an isotopy that keeps the punctures induce the same map of classes.  So a
  translation of the plane does not change the class of a link.
* The map of skein modules is multiplicative for the product by stacking, the relation at a
  puncture goes to the relation at its image, and with suitable coefficients no link goes to zero.
* The half-turn of the plane with three punctures on a line carries the class of the arc between
  the left two punctures to that of the arc between the right two.
-/

namespace Published2.RogerYang.MapSanity

open scoped Manifold ContDiff
open Function Set Skein.RogerYang LinkImageSanity

-- The plane is a manifold over itself, not by the path of `TopCat.of.chartedSpace`.
attribute [local instance 2000] chartedSpaceSelf

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {S' : Type*} [TopologicalSpace S']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S'] [T2Space S']
  {S'' : Type*} [TopologicalSpace S''] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'']
  [IsManifold (𝓡 2) ∞ S''] [T2Space S''] {V : Set S'} {f : S → S'} {g : S' → S''}

/-! ### Isotopy classes -/

section Classes

variable (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f) (hinj : Injective f)

/-- The class of a link goes to the class of its image. -/
theorem mapClass_mk (L : Link (f ⁻¹' V)) :
    mapClass hf hinj (LinkClass.mk L) = LinkClass.mk (mapLink hf hinj L) :=
  rfl

/-- The identity of a surface keeps every class. -/
theorem mapClass_id (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (id : S' → S')) (c : LinkClass V) :
    mapClass hf injective_id c = c := by
  induction c using Quot.ind with
  | mk L => exact congrArg LinkClass.mk (mapLink_id hf L)

/-- The map of classes of a composite is the composite of the maps. -/
theorem mapClass_comp {V : Set S''} (hg : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ g)
    (hginj : Injective g) (hgf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (g ∘ f))
    (c : LinkClass (f ⁻¹' (g ⁻¹' V))) :
    mapClass hg hginj (mapClass hf hinj c) = mapClass hgf (hginj.comp hinj) c := by
  induction c using Quot.ind with
  | mk L => exact congrArg LinkClass.mk (mapLink_comp hf hinj hg hginj hgf L)

/-- Embeddings at the two ends of a smooth family of embeddings with the same punctures carry a
link to isotopic links, so they induce the same map of classes. -/
theorem mapClass_eq_of_isotopy {F : ℝ → S → S'}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × S => F p.1 p.2)
    (hd : ∀ r, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (F r)) (hi : ∀ r, Injective (F r))
    (hV : ∀ r, F r ⁻¹' V = F 0 ⁻¹' V) {L : Link (F 0 ⁻¹' V)} {L' : Link (F 1 ⁻¹' V)}
    (h : L'.1 = L.1) :
    mapClass (hd 0) (hi 0) (LinkClass.mk L) = mapClass (hd 1) (hi 1) (LinkClass.mk L') := by
  obtain ⟨n, m, c, a, hP, hL⟩ := L.2
  refine Quot.sound ⟨n, m, fun r i => Prod.map (F r) id ∘ c i, fun r j => Prod.map (F r) id ∘ a j,
    ⟨fun i => ?_, fun j => ?_⟩, fun r _ => ?_, ?_, ?_⟩
  · have hc := (hP.1.1 i).comp (contDiff_snd (E := ℝ) (F := ℝ × ℝ)).contMDiff
    exact (hF.comp (contDiff_fst.contMDiff.prodMk (contMDiff_fst.comp hc))).prodMk
      (contMDiff_snd.comp hc)
  · have ha := (hP.2.2.1 j).comp (contDiff_snd (E := ℝ) (F := ℝ × ℝ)).contMDiff.contMDiffOn
      (s := univ ×ˢ Skein.bandRect) fun p hp => hp.2
    exact (hF.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      (contMDiff_fst.comp_contMDiffOn ha))).prodMk (contMDiff_snd.comp_contMDiffOn ha)
  · rw [← hV r] at hP
    exact hP.comp_prodMap (hd r) (hi r)
  · rw [Skein.TangleStack.bandSystemSet_comp, ← hL]
    rfl
  · rw [Skein.TangleStack.bandSystemSet_comp, ← hL, ← h]
    rfl

end Classes

/-- The half-turn carries the class of the arc from the left one of three punctures on a line to the
middle one to the class of the arc from the middle one to the right one. -/
theorem mapClass_halfTurn
    (h : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ fun x : EuclideanSpace ℝ (Fin 2) => -x) :
    ∃ (L : Link ((fun x => -x) ⁻¹' Plane.threePunctures)) (L' : Link Plane.threePunctures),
      L.1 = Plane.graphBand 0 0 (-5) 0 '' Skein.bandRect ∧
        L'.1 = Plane.graphBand 0 0 0 5 '' Skein.bandRect ∧
          mapClass h neg_injective (LinkClass.mk L) = LinkClass.mk L' := by
  obtain ⟨L, L', hL, hL', e⟩ := mapLink_halfTurn h
  exact ⟨L, L', hL, hL', congrArg LinkClass.mk e⟩

/-- A translation of the plane is a diffeomorphism. -/
theorem isLocalDiffeomorph_add (a : EuclideanSpace ℝ (Fin 2)) :
    IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ fun x : EuclideanSpace ℝ (Fin 2) => x + a :=
  Diffeomorph.isLocalDiffeomorph ⟨Equiv.addRight a, (contDiff_id.add contDiff_const).contMDiff,
    (contDiff_id.add contDiff_const).contMDiff⟩

/-- A translation of the plane keeps the class of every link without ends. -/
theorem mk_mapLink_add (a : EuclideanSpace ℝ (Fin 2))
    (L : Link (∅ : Set (EuclideanSpace ℝ (Fin 2)))) :
    LinkClass.mk (mapLink (V := ∅) (isLocalDiffeomorph_add a) (add_left_injective a) L) =
      LinkClass.mk L := by
  have h := mapClass_eq_of_isotopy (V := ∅) (L := L) (L' := L)
    (F := fun r (x : EuclideanSpace ℝ (Fin 2)) => x + r • a)
    (contMDiff_snd.add (contMDiff_fst.smul contMDiff_const))
    (fun r => isLocalDiffeomorph_add (r • a)) (fun r => add_left_injective (r • a))
    (fun r => rfl) rfl
  have h0 : mapLink (V := ∅) (isLocalDiffeomorph_add ((0 : ℝ) • a)) (add_left_injective _) L = L :=
    Subtype.ext (Set.ext fun ⟨y, t⟩ => (mem_mapLink_iff _ _ _ _ _).trans (by simp))
  have h1 : mapLink (V := ∅) (isLocalDiffeomorph_add ((1 : ℝ) • a)) (add_left_injective _) L =
      mapLink (V := ∅) (isLocalDiffeomorph_add a) (add_left_injective a) L :=
    Subtype.ext (Set.ext fun ⟨y, t⟩ => by simp only [mem_mapLink_iff, one_smul])
  rw [mapClass_mk, mapClass_mk, h0, h1] at h
  exact h.symm

/-! ### Skein modules -/

section Modules

open ModuleSanity

variable (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f) (hinj : Injective f)
  {o : Manifold.Orientation (𝓡 2) S} {o' : Manifold.Orientation (𝓡 2) S'}
  {o'' : Manifold.Orientation (𝓡 2) S''} (ho : o.Preserves o' f) (R : Type*) [CommRing R] (s : Rˣ)

/-- The class of a link in the skein module goes to the class of its image. -/
theorem mapSkein_mk (u : V → Rˣ) (L : Link (f ⁻¹' V)) :
    mapSkein hf hinj ho R s u (SkeinModule.mk o R s _ L) =
      SkeinModule.mk o' R s u (mapLink hf hinj L) :=
  (Submodule.mapQ_apply _ _ _ _).trans (congrArg Submodule.Quotient.mk Finsupp.mapDomain_single)

/-- The identity of a surface induces the identity of the skein module. -/
theorem mapSkein_id (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (id : S' → S')) (ho : o'.Preserves o' id)
    (u : V → Rˣ) : mapSkein hf injective_id ho R s u = LinearMap.id :=
  linearMap_ext o' R s u fun L =>
    (mapSkein_mk hf injective_id ho R s u L).trans (congrArg _ (mapLink_id hf L))

/-- The map of skein modules of a composite is the composite of the maps. -/
theorem mapSkein_comp {V : Set S''} (hg : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ g)
    (hginj : Injective g) (hgo : o'.Preserves o'' g)
    (hgf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (g ∘ f)) (hgfo : o.Preserves o'' (g ∘ f))
    (u : V → Rˣ) :
    (mapSkein hg hginj hgo R s u).comp (mapSkein hf hinj ho R s fun v => u ⟨g v, v.2⟩) =
      mapSkein hgf (hginj.comp hinj) hgfo R s u :=
  linearMap_ext _ R s _ fun L => by
    rw [LinearMap.comp_apply, mapSkein_mk, mapSkein_mk, mapLink_comp hf hinj hg hginj hgf]
    exact (mapSkein_mk hgf (hginj.comp hinj) hgfo R s u L).symm

/-- A map that equals the identity induces an isomorphism of skein modules. -/
theorem mapSkein_bijective_of_eq_id {h : S' → S'} (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ h)
    (hinj : Injective h) (ho : o'.Preserves o' h) (u : V → Rˣ) (e : h = id) :
    Bijective (mapSkein hf hinj ho R s u) := by
  subst e
  rw [mapSkein_id]
  exact bijective_id

/-- A diffeomorphism induces an isomorphism of skein modules. -/
theorem mapSkein_bijective (Φ : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S') (ho : o.Preserves o' Φ) (u : V → Rˣ) :
    Bijective (mapSkein Φ.isLocalDiffeomorph Φ.injective ho R s u) := by
  have ho' : o'.Preserves o Φ.symm := ho.diffeomorph_symm
  have h1 : Φ.symm ∘ Φ = id := funext Φ.symm_apply_apply
  have h2 : Φ ∘ Φ.symm = id := funext Φ.apply_symm_apply
  constructor
  · obtain ⟨W, rfl⟩ : ∃ W, V = Φ.symm ⁻¹' W := ⟨Φ ⁻¹' V, by rw [← preimage_comp, h2]; rfl⟩
    obtain ⟨u, rfl⟩ : ∃ u' : W → Rˣ, u = fun v : Φ.symm ⁻¹' W => u' ⟨Φ.symm v, v.2⟩ :=
      ⟨fun w => u ⟨Φ w, by simp⟩, by simp⟩
    have e := mapSkein_comp Φ.isLocalDiffeomorph Φ.injective ho R s Φ.symm.isLocalDiffeomorph
      Φ.symm.injective ho' (by rw [h1]; exact (Diffeomorph.refl _ _ _).isLocalDiffeomorph)
      (by rw [h1]; exact fun x => o.preservesAt_id x) u
    refine Injective.of_comp (f := mapSkein Φ.symm.isLocalDiffeomorph Φ.symm.injective ho' R s u) ?_
    rw [← LinearMap.coe_comp, e]
    exact (mapSkein_bijective_of_eq_id R s _ _ _ u h1).injective
  · have e := mapSkein_comp Φ.symm.isLocalDiffeomorph Φ.symm.injective ho' R s Φ.isLocalDiffeomorph
      Φ.injective ho (by rw [h2]; exact (Diffeomorph.refl _ _ _).isLocalDiffeomorph)
      (by rw [h2]; exact fun x => o'.preservesAt_id x) u
    refine Surjective.of_comp (g := mapSkein Φ.symm.isLocalDiffeomorph Φ.symm.injective ho' R s
      fun v => u ⟨Φ v, v.2⟩) ?_
    rw [← LinearMap.coe_comp, e]
    exact (mapSkein_bijective_of_eq_id R s _ _ _ u h2).surjective

/-- The map of skein modules is multiplicative for the products by stacking. -/
theorem mapSkein_mul (u : V → Rˣ)
    {mul : SkeinModule o R s (fun v : f ⁻¹' V => u ⟨f v, v.2⟩) →ₗ[R]
      SkeinModule o R s (fun v : f ⁻¹' V => u ⟨f v, v.2⟩) →ₗ[R]
      SkeinModule o R s (fun v : f ⁻¹' V => u ⟨f v, v.2⟩)}
    {mul' : SkeinModule o' R s u →ₗ[R] SkeinModule o' R s u →ₗ[R] SkeinModule o' R s u}
    (h : ∀ L L', mul (SkeinModule.mk o R s _ L) (SkeinModule.mk o R s _ L') =
      SkeinModule.mk o R s _ (L.stack L'))
    (h' : ∀ L L', mul' (SkeinModule.mk o' R s u L) (SkeinModule.mk o' R s u L') =
      SkeinModule.mk o' R s u (L.stack L')) (x y) :
    mapSkein hf hinj ho R s u (mul x y) =
      mul' (mapSkein hf hinj ho R s u x) (mapSkein hf hinj ho R s u y) := by
  let F := mapSkein hf hinj ho R s u
  have e : mul.compr₂ F = mul'.compl₁₂ F F :=
    linearMap_ext _ R s _ fun L => linearMap_ext _ R s _ fun L' => by
      show F (mul _ _) = mul' (F _) (F _)
      rw [h, mapSkein_mk, mapSkein_mk, mapSkein_mk, h', mapLink_stack]
  exact LinearMap.congr_fun (LinearMap.congr_fun e x) y

include ho in
/-- Two strands that end at a puncture and their resolutions have images that satisfy the
relation for the variable of the image of the puncture. -/
theorem mapSkein_puncture (u : V → Rˣ) (v : f ⁻¹' V) {Lp Ll Lr : Link (f ⁻¹' V)}
    (h : IsPunctureTriple o v.1 Lp Ll Lr) :
    (u ⟨f v, v.2⟩ : R) • SkeinModule.mk o' R s u (mapLink hf hinj Lp) =
      (s : R) • SkeinModule.mk o' R s u (mapLink hf hinj Ll) +
        ((s⁻¹ : Rˣ) : R) • SkeinModule.mk o' R s u (mapLink hf hinj Lr) := by
  have e := congrArg (mapSkein hf hinj ho R s u) (mk_puncture o R s _ v h)
  rwa [map_add, map_smul, map_smul, map_smul, mapSkein_mk, mapSkein_mk, mapSkein_mk] at e

/-- With coefficients in `ℤ/13` and the values `2` and `9` no link goes to zero. -/
theorem mapSkein_mk_ne_zero (L : Link (f ⁻¹' V)) :
    mapSkein hf hinj ho (ZMod 13) two (fun _ : V => nine) (SkeinModule.mk o _ _ _ L) ≠ 0 := by
  rw [mapSkein_mk]
  exact mk_ne_zero_mod13 o' _

end Modules

/-- The half-turn preserves the orientation of the plane.  It carries the element of the skein module
given by the arc from the left one of three punctures on a line to the middle one to the element
given by the arc from the middle one to the right one. -/
theorem mapSkein_halfTurn
    (h : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ fun x : EuclideanSpace ℝ (Fin 2) => -x) :
    ∃ ho : (Manifold.Orientation.euclidean 2).Preserves (Manifold.Orientation.euclidean 2)
        fun x => -x,
      ∃ (L : Link ((fun x => -x) ⁻¹' Plane.threePunctures)) (L' : Link Plane.threePunctures),
        L.1 = Plane.graphBand 0 0 (-5) 0 '' Skein.bandRect ∧
          L'.1 = Plane.graphBand 0 0 0 5 '' Skein.bandRect ∧
            ∀ (R : Type) [CommRing R] (s : Rˣ) (u : Plane.threePunctures → Rˣ),
              mapSkein h neg_injective ho R s u (SkeinModule.mk _ R s _ L) =
                SkeinModule.mk _ R s u L' := by
  have ho := (Manifold.Orientation.euclidean_preserves_neg_iff 2).2 even_two
  obtain ⟨L, L', hL, hL', e⟩ := mapLink_halfTurn h
  exact ⟨ho, L, L', hL, hL', fun R _ s u =>
    (mapSkein_mk _ _ ho R s u L).trans (congrArg _ e)⟩

end Published2.RogerYang.MapSanity
