/-
Tests of the local degree of a map of a finite-dimensional real vector space to itself.
-/
import Canon.Lemmas.LocalDegree.TranslationInvariant
import Canon.Lemmas.Manifold.Orientation.HomeomorphLocalDegree
import Canon.Lemmas.SingularHomology.CirclePower
import Canon.Lemmas.SingularHomology.HomotopicChainMap
import Canon.Lemmas.SingularHomology.Pair
import Canon.Lemmas.SingularHomology.ZeroSetClass
import Canon.Lemmas.SpineCalculus.RelativeHomotopy
import Canon.Topology.OrientationPreserving.LocalDegree
import Canon.Topology.OrientationPreserving.TranslationOrientation

/-!
# Tests for the local degree

* The maps of local homology compose, and homotopic maps induce the same one.  An open embedding
  induces an isomorphism and a map that misses the point zero.  The power map `z ↦ z ^ k` of the
  plane induces the multiplication by `k` at zero.
* In a neighbourhood on which the map is continuous and has an isolated value it has exactly one
  local degree, and this does not depend on the neighbourhood.  Only the values near the point
  matter.  The local degrees of composites multiply.
* The local degree is `1` for the identity and for translations, `k` for `z ↦ z ^ k` at zero, and
  `0` for the absolute value on the line and for every map that misses a ray.  For a differentiable
  map with an invertible derivative it is the sign of the determinant.  A constant map has none.
* It is the local degree of maps between oriented manifolds, `Published3.HasLocalDegree`, for each
  of the two orientations of the space that are invariant under translations.  It is `1` exactly for
  the maps that preserve orientation in the sense of `IsOrientationPreservingAt`.
-/

namespace ComparisonTheorems.LocalDegree.Sanity

open AlgebraicTopology CategoryTheory Module Set

universe u

section General

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- **Composites.**  The maps of local homology compose. -/
theorem localHomologyMap_comp {f : C(X, Y)} {k : C(Y, Z)} {h : C(X, Z)} (hh : ∀ x, h x = k (f x))
    {p : X} {q : Y} {r : Z} (hf : ∀ y, f y = q → y = p) (hk : ∀ y, k y = r → y = q)
    (hr : ∀ y, h y = r → y = p) (i : ℕ) :
    localHomologyMap f p q hf i ≫ localHomologyMap k q r hk i = localHomologyMap h p r hr i := by
  obtain rfl : h = k.comp f := ContinuousMap.ext hh
  exact (relativeHomology.map_comp ℤ f k (subset_univ {p}ᶜ) (subset_univ {q}ᶜ) (subset_univ {r}ᶜ)
    (mapsTo_univ _ _) (fun y hy h => hy (hf y h)) (mapsTo_univ _ _) (fun y hy h => hy (hk y h))
    i).symm

/-- **Identity.**  The identity induces the identity of the local homology. -/
theorem localHomologyMap_id (p : X) (i : ℕ) :
    localHomologyMap (ContinuousMap.id X) p p (fun _ h => h) i = 𝟙 _ :=
  relativeHomology.map_id ℤ _ _ _ i

/-- **Open embeddings** into a space with closed points induce isomorphisms of local homology. -/
theorem bijective_localHomologyMap [T1Space Y] {f : C(X, Y)} (hf : Topology.IsOpenEmbedding f)
    {p : X} {q : Y} (hpq : f p = q) (h : ∀ y, f y = q → y = p) (i : ℕ) :
    Function.Bijective (localHomologyMap f p q h i).hom := by
  subst hpq
  exact homologyAlong.bijective_map_singleton_of_isOpenEmbedding ℤ f hf p isClosed_singleton _ i

/-- **Homotopies** through maps that take the value `q` at no point other than `p` do not change the
map of local homology. -/
theorem localHomologyMap_eq_of_homotopy {f k : C(X, Y)} {p : X} {q : Y}
    (hf : ∀ y, f y = q → y = p) (hk : ∀ y, k y = q → y = p) (H : f.Homotopy k)
    (hH : ∀ t y, H (t, y) = q → y = p) (i : ℕ) :
    localHomologyMap f p q hf i = localHomologyMap k p q hk i :=
  SpineCalculus.relativeHomology_map_eq_of_homotopy ℤ (B := {p}ᶜ) (B' := {q}ᶜ)
    (fun y hy h => hy (hf y h)) (fun y hy h => hy (hk y h)) ⟨fun z => H (z.2, z.1), by fun_prop⟩
    H.apply_zero H.apply_one (fun y hy t h => hy (hH t y h)) i

/-- **Value.**  A map that misses the point `q` induces zero. -/
theorem localHomologyMap_eq_zero {f : C(X, Y)} {p : X} {q : Y} (hq : ∀ y, f y ≠ q) (i : ℕ) :
    localHomologyMap f p q (fun y h => (hq y h).elim) i = 0 :=
  relativeHomology.map_eq_zero_of_mapsTo ℤ f _ _ (mapsTo_univ _ _) _ (fun y _ => hq y) i

end General

section Space

variable {E : Type u} [NormedAddCommGroup E] {W : Set E} {x : E}

/-- **Excision.**  The inclusion of an open neighbourhood `W` of `x` induces an isomorphism of
`H_i(W, W ∖ {x})` to `H_i(E, E ∖ {x})`. -/
theorem bijective_localHomologyMap_val (hW : IsOpen W) (hx : x ∈ W) (i : ℕ) :
    Function.Bijective (localHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ (⟨x, hx⟩ : W) x
      (fun _ h => Subtype.ext h) i).hom :=
  bijective_localHomologyMap hW.isOpenEmbedding_subtypeVal rfl _ i

/-- **Translations** induce isomorphisms of `H_i(E, E ∖ {x})` to `H_i(E, E ∖ {y})`. -/
theorem bijective_localHomologyMap_translation (x y : E) (i : ℕ) :
    Function.Bijective (localHomologyMap ⟨fun z => z + (y - x), continuous_id.add continuous_const⟩
      x y (fun _ h => (eq_sub_of_add_eq h).trans (sub_sub_cancel _ _)) i).hom :=
  bijective_localHomologyMap (Homeomorph.addRight (y - x)).isOpenEmbedding (add_sub_cancel x y) _ i

end Space

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {g : E → E}
  {V W : Set E} {x : E} {d e : ℤ}

/-- The group `H_n(E, E ∖ {y})` is infinite cyclic, for `n` the dimension of `E`. -/
theorem exists_bijective_zsmul (y : E) :
    ∃ μ : homologyAlong ℤ ({y} : Set E) (finrank ℝ E), Function.Bijective fun r : ℤ => r • μ := by
  obtain ⟨μ, hμ⟩ := homologyAlong.exists_bijective_smul_singleton ℤ y
  exact ⟨μ, by convert hμ using 2; exact (int_smul_eq_zsmul _ _ _).symm⟩

/-- **Existence and uniqueness.**  If `g` is continuous on an open neighbourhood of `x` and takes
the value `g x` there only at `x`, it has exactly one local degree at `x` in it. -/
theorem existsUnique_hasLocalDegreeOn (hW : IsOpen W) (hx : x ∈ W) (hc : ContinuousOn g W)
    (hg : ∀ y ∈ W, g y = g x → y = x) : ∃! d, HasLocalDegreeOn g W x d := by
  obtain ⟨μ, hμ⟩ := exists_bijective_zsmul (g x)
  have hθ := (bijective_localHomologyMap_translation x (g x) (finrank ℝ E)).comp
    (bijective_localHomologyMap_val hW hx (finrank ℝ E))
  rw [← LinearMap.coe_comp, ← ModuleCat.hom_comp] at hθ
  obtain ⟨d, hd, hu⟩ := existsUnique_eq_zsmul hθ hμ
    (localHomologyMap ⟨W.domRestrict g, hc.domRestrict⟩ ⟨x, hx⟩ (g x)
      (fun y h => Subtype.ext (hg y y.2 h)) (finrank ℝ E))
  exact ⟨d, ⟨hW, hx, hc, hg, hd⟩, fun e he => hu e he.map_eq⟩

/-- **Smaller neighbourhoods** give the same local degree. -/
theorem hasLocalDegreeOn_mono (h : HasLocalDegreeOn g W x d) (hV : IsOpen V) (hx : x ∈ V)
    (hVW : V ⊆ W) : HasLocalDegreeOn g V x d := by
  obtain ⟨hW, hxW, hc, hg, heq⟩ := h
  have hi : ∀ y : V, inclusion hVW y = ⟨x, hxW⟩ → y = ⟨x, hx⟩ := fun y hy =>
    inclusion_injective hVW hy
  refine ⟨hV, hx, hc.mono hVW, fun y hy => hg y (hVW hy), ?_⟩
  have h₁ := localHomologyMap_comp (f := ⟨inclusion hVW, continuous_inclusion hVW⟩)
    (k := ⟨W.domRestrict g, hc.domRestrict⟩) (h := ⟨V.domRestrict g, (hc.mono hVW).domRestrict⟩)
    (fun _ => rfl) (p := ⟨x, hx⟩) (q := ⟨x, hxW⟩) (r := g x) hi
    (fun y h => Subtype.ext (hg y y.2 h)) (fun y h => Subtype.ext (hg y (hVW y.2) h)) (finrank ℝ E)
  have h₂ := localHomologyMap_comp (f := ⟨inclusion hVW, continuous_inclusion hVW⟩)
    (k := ⟨Subtype.val, continuous_subtype_val⟩) (h := ⟨Subtype.val, continuous_subtype_val⟩)
    (fun _ => rfl) (p := ⟨x, hx⟩) (q := ⟨x, hxW⟩) (r := x) hi
    (fun _ h => Subtype.ext h) (fun _ h => Subtype.ext h) (finrank ℝ E)
  rw [← h₁, heq, ← h₂, Preadditive.comp_zsmul, Category.assoc]

/-- **Independence of the neighbourhood.** -/
theorem eq_of_hasLocalDegreeOn (h : HasLocalDegreeOn g V x d) (h' : HasLocalDegreeOn g W x e) :
    d = e := by
  have hx : x ∈ V ∩ W := ⟨h.mem, h'.mem⟩
  have hVW : IsOpen (V ∩ W) := h.isOpen.inter h'.isOpen
  exact (existsUnique_hasLocalDegreeOn hVW hx (h.continuousOn.mono inter_subset_left)
    fun y hy => h.eq_of_apply_eq y hy.1).unique (hasLocalDegreeOn_mono h hVW hx inter_subset_left)
    (hasLocalDegreeOn_mono h' hVW hx inter_subset_right)

/-- **Locality.**  Only the values of the map near the point matter. -/
theorem hasLocalDegreeOn_congr {k : E → E} (h : HasLocalDegreeOn g W x d) (hk : EqOn k g W) :
    HasLocalDegreeOn k W x d := by
  obtain ⟨hW, hx, hc, hg, heq⟩ := h
  have hkx : g x = k x := (hk hx).symm
  refine ⟨hW, hx, hc.congr hk, fun y hy hyx => hg y hy ?_, ?_⟩
  · rw [← hk hy, hyx, hk hx]
  · have key : ∀ (q : E) (_ : g x = q) (h₁ : ∀ y : W, W.domRestrict g y = q → y = ⟨x, hx⟩)
        (h₂ : ∀ y : E, y + (q - x) = q → y = x),
        localHomologyMap ⟨W.domRestrict g, hc.domRestrict⟩ ⟨x, hx⟩ q h₁ (finrank ℝ E) =
          d • (localHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ (⟨x, hx⟩ : W) x
            (fun _ h => Subtype.ext h) (finrank ℝ E) ≫
          localHomologyMap ⟨fun y => y + (q - x), continuous_id.add continuous_const⟩ x q h₂
            (finrank ℝ E)) := by
      rintro _ rfl _ _
      exact heq
    have hr : W.domRestrict k = W.domRestrict g := funext fun y => hk y.2
    simp only [hr]
    exact key _ hkx _ _

/-- **Value.**  A map that is a translation near `x` has the local degree `1` there. -/
theorem hasLocalDegreeOn_one (hW : IsOpen W) (hx : x ∈ W) (h : ∀ y ∈ W, g y = y + (g x - x)) :
    HasLocalDegreeOn g W x 1 := by
  have hg : ∀ y ∈ W, g y = g x → y = x := fun y hy hyx =>
    (eq_sub_of_add_eq ((h y hy).symm.trans hyx)).trans (sub_sub_cancel _ _)
  refine ⟨hW, hx, (continuous_id.add continuous_const).continuousOn.congr h, hg, ?_⟩
  rw [one_smul]
  exact (localHomologyMap_comp (fun y : W => h y y.2) _ _ _ _).symm

/-- **Value.**  The identity has the local degree `1` at every point. -/
theorem hasLocalDegreeOn_id (hW : IsOpen W) (hx : x ∈ W) : HasLocalDegreeOn (id : E → E) W x 1 :=
  hasLocalDegreeOn_one hW hx fun y _ => by simp

/-- **Value.**  In dimension zero every map has the local degree `1`. -/
theorem hasLocalDegreeOn_of_finrank_eq_zero (h : finrank ℝ E = 0) (g : E → E) (x : E) :
    HasLocalDegreeOn g univ x 1 := by
  have := finrank_zero_iff.1 h
  exact hasLocalDegreeOn_one isOpen_univ (mem_univ x) fun _ _ => Subsingleton.elim _ _

/-- **Non-example.**  A constant map has no local degree, except in dimension zero. -/
theorem not_hasLocalDegreeOn_const [Nontrivial E] (c : E) :
    ¬ HasLocalDegreeOn (fun _ => c) W x d := fun h => by
  have := Module.punctured_nhds_neBot ℝ E x
  obtain ⟨y, hy, hyW⟩ := this.nonempty_of_mem (Filter.inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (h.isOpen.mem_nhds h.mem)))
  exact hy (h.eq_of_apply_eq y hyW rfl)

/-- **Composites.**  Local degrees multiply. -/
theorem hasLocalDegreeOn_comp {k : E → E} (hk : HasLocalDegreeOn k V (g x) e)
    (hg : HasLocalDegreeOn g W x d) : HasLocalDegreeOn (k ∘ g) (W ∩ g ⁻¹' V) x (e * d) := by
  have hU : IsOpen (W ∩ g ⁻¹' V) := hg.continuousOn.isOpen_inter_preimage hg.isOpen hk.isOpen
  have hx : x ∈ W ∩ g ⁻¹' V := ⟨hg.mem, hk.mem⟩
  have hU' := hasLocalDegreeOn_mono hg hU hx inter_subset_left
  have hc : ContinuousOn (k ∘ g) (W ∩ g ⁻¹' V) :=
    hk.continuousOn.comp hU'.continuousOn fun y hy => hy.2
  have hi : ∀ y ∈ W ∩ g ⁻¹' V, k (g y) = k (g x) → y = x := fun y hy h =>
    hg.eq_of_apply_eq y hy.1 (hk.eq_of_apply_eq (g y) hy.2 h)
  refine ⟨hU, hx, hc, hi, ?_⟩
  let G : C(↥(W ∩ g ⁻¹' V), V) :=
    ⟨fun y => ⟨g y, y.2.2⟩, hU'.continuousOn.domRestrict.subtype_mk _⟩
  have hG : ∀ y, G y = ⟨g x, hk.mem⟩ → y = ⟨x, hx⟩ := fun y h =>
    Subtype.ext (hg.eq_of_apply_eq y y.2.1 (congrArg Subtype.val h))
  have ht : ∀ p q y : E, y + (q - p) = q → y = p := fun p q y h =>
    (eq_sub_of_add_eq h).trans (sub_sub_cancel _ _)
  have h₁ := localHomologyMap_comp (f := G) (k := ⟨V.domRestrict k, hk.continuousOn.domRestrict⟩)
    (h := ⟨(W ∩ g ⁻¹' V).domRestrict (k ∘ g), hc.domRestrict⟩) (fun _ => rfl) (r := k (g x)) hG
    (fun y h => Subtype.ext (hk.eq_of_apply_eq y y.2 h)) (fun y h => Subtype.ext (hi y y.2 h))
    (finrank ℝ E)
  have h₂ := localHomologyMap_comp (f := G) (k := ⟨Subtype.val, continuous_subtype_val⟩)
    (h := ⟨(W ∩ g ⁻¹' V).domRestrict g, hU'.continuousOn.domRestrict⟩) (fun _ => rfl) (r := g x) hG
    (fun y h => Subtype.ext h) (fun y h => Subtype.ext (hU'.eq_of_apply_eq y y.2 h)) (finrank ℝ E)
  have h₃ := localHomologyMap_comp (f := ⟨fun y : E => y + (g x - x), by fun_prop⟩)
    (k := ⟨fun y : E => y + (k (g x) - g x), by fun_prop⟩)
    (h := ⟨fun y : E => y + (k (g x) - x), by fun_prop⟩) (fun y => by simp [add_assoc])
    (p := x) (q := g x) (r := k (g x)) (ht _ _) (ht _ _) (ht _ _) (finrank ℝ E)
  refine h₁.symm.trans ?_
  rw [hk.map_eq, Preadditive.comp_zsmul, ← Category.assoc, h₂, hU'.map_eq, Preadditive.zsmul_comp,
    Category.assoc, h₃, smul_smul]
  rfl

/-- **Link.**  The local degree is that of a map between oriented manifolds, for each orientation of
the space that is invariant under translations. -/
theorem exists_hasLocalDegreeOn_iff (μ₀ : TopManifold.LocalOrientation ℤ (finrank ℝ E) E 0) :
    (∃ W, HasLocalDegreeOn g W x d) ↔
      Published3.HasLocalDegree (translationOrientation μ₀) (translationOrientation μ₀) g x d := by
  have key : ∀ (W : Set E) (hW : IsOpen W) (hx : x ∈ W) (hc : ContinuousOn g W)
      (hg : ∀ y ∈ W, g y = g x → y = x), HasLocalDegreeOn g W x d ↔ Published3.HasLocalDegree
        (translationOrientation μ₀) (translationOrientation μ₀) g x d := by
    intro W hW hx hc hg
    let t : C(W, E) := ⟨fun y => y + (g x - x), by fun_prop⟩
    have ht : ∀ y, t y = g x → y = ⟨x, hx⟩ := fun y h =>
      Subtype.ext ((eq_sub_of_add_eq h).trans (sub_sub_cancel _ _))
    have h₁ := localHomologyMap_comp (f := (⟨Subtype.val, continuous_subtype_val⟩ : C(W, E)))
      (k := ⟨fun y : E => y + (g x - x), by fun_prop⟩) (h := t) (fun _ => rfl) (p := ⟨x, hx⟩)
      (fun _ h => Subtype.ext h) (fun _ h => (eq_sub_of_add_eq h).trans (sub_sub_cancel _ _)) ht
      (finrank ℝ E)
    refine Iff.trans ?_ (hasLocalDegree_iff_map_eq_zsmul_translation (fun _ => rfl) hW
      (x := ⟨x, hx⟩) (f := ⟨W.domRestrict g, hc.domRestrict⟩) (t := t) (fun _ => rfl) (fun _ => rfl)
      (fun y hy hyx => hy (Subtype.ext (hg y y.2 hyx))) fun y hy hyx => hy (ht y hyx)).symm
    refine ⟨fun h => ?_, fun h => ⟨hW, hx, hc, hg, ?_⟩⟩
    · have := h.map_eq
      rw [h₁] at this
      exact this
    · rw [h₁]
      exact h
  refine ⟨fun ⟨W, h⟩ => (key W h.isOpen h.mem h.continuousOn h.eq_of_apply_eq).1 h, fun h => ?_⟩
  obtain ⟨U, ⟨p, hp⟩, hc, hg, -, hU, rfl, -⟩ := id h
  exact ⟨U, (key U hU hp (continuousOn_iff_continuous_domRestrict.2 hc) fun y hy hyx =>
    by_contra fun hne => hg (x := ⟨y, hy⟩) (fun h' => hne (congrArg Subtype.val h')) hyx).2 h⟩

/-- **Link.**  The local degree is `1` exactly when the map can be deformed into a translation near
the point. -/
theorem hasLocalDegreeOn_one_iff (hW : IsOpen W) (hx : x ∈ W) (hc : ContinuousOn g W)
    (hg : ∀ y ∈ W, g y = g x → y = x) :
    HasLocalDegreeOn g W x 1 ↔ IsOrientationPreservingAt g x := by
  let t : C(W, E) := ⟨fun y => y + (g x - x), by fun_prop⟩
  have ht : ∀ y, t y = g x → y = ⟨x, hx⟩ := fun y h =>
    Subtype.ext ((eq_sub_of_add_eq h).trans (sub_sub_cancel _ _))
  have h₁ := localHomologyMap_comp (f := (⟨Subtype.val, continuous_subtype_val⟩ : C(W, E)))
    (k := ⟨fun y : E => y + (g x - x), by fun_prop⟩) (h := t) (fun _ => rfl) (p := ⟨x, hx⟩)
    (fun _ h => Subtype.ext h) (fun _ h => (eq_sub_of_add_eq h).trans (sub_sub_cancel _ _)) ht
    (finrank ℝ E)
  constructor
  · intro h
    refine isOrientationPreservingAt_of_map_eq hW (x := ⟨x, hx⟩)
      (f := ⟨W.domRestrict g, hc.domRestrict⟩) (t := t) (fun _ => rfl) (fun _ => rfl)
      (fun y hy hyx => hy (Subtype.ext (hg y y.2 hyx))) (fun y hy hyx => hy (ht y hyx)) ?_
    have := h.map_eq
    rw [one_smul, h₁] at this
    exact this
  · intro h
    refine ⟨hW, hx, hc, hg, ?_⟩
    rw [one_smul, h₁]
    exact map_eq_of_isOrientationPreservingAt ℤ hW (x := ⟨x, hx⟩) h (fun _ => rfl) (fun _ => rfl)
      (fun y hy hyx => hy (Subtype.ext (hg y y.2 hyx))) (fun y hy hyx => hy (ht y hyx)) _

/-- **Derivatives.**  If `g` is differentiable at `x` with an invertible derivative `L`, the local
degree at `x` is the sign of the determinant of `L`. -/
theorem hasLocalDegreeOn_sign_det {L : E →L[ℝ] E} (hL : HasFDerivAt g L x) (h0 : L.det ≠ 0)
    (hW : IsOpen W) (hx : x ∈ W) (hc : ContinuousOn g W) (hg : ∀ y ∈ W, g y = g x → y = x) :
    HasLocalDegreeOn g W x (SignType.sign L.det) := by
  have hcx : ∀ᶠ y in nhds x, ContinuousAt g y := by
    filter_upwards [hW.mem_nhds hx] with y hy using hc.continuousAt (hW.mem_nhds hy)
  obtain hneg | hpos := lt_or_gt_of_ne h0
  · obtain ⟨d, hd, -⟩ := existsUnique_hasLocalDegreeOn hW hx hc hg
    let Λ := L.toContinuousLinearEquivOfDetNeZero h0
    have hΛ : ∀ v, Λ v = L v := fun v => rfl
    obtain ⟨e, he, -⟩ := existsUnique_hasLocalDegreeOn (g := Λ.symm) (x := g x) isOpen_univ
      (mem_univ _) Λ.symm.continuous.continuousOn fun y _ h => Λ.symm.injective h
    have hcomp := hasLocalDegreeOn_comp he hd
    have hid : HasFDerivAt (Λ.symm ∘ g) (ContinuousLinearMap.id ℝ E) x := by
      have h1 := (Λ.symm : E →L[ℝ] E).hasFDerivAt.comp x hL
      have e : (Λ.symm : E →L[ℝ] E).comp L = ContinuousLinearMap.id ℝ E := by
        ext v
        exact (congrArg Λ.symm (hΛ v).symm).trans (Λ.symm_apply_apply v)
      rwa [e] at h1
    have h1 := (hasLocalDegreeOn_one_iff hcomp.isOpen hcomp.mem hcomp.continuousOn
      hcomp.eq_of_apply_eq).2 (isOrientationPreservingAt_of_hasFDerivAt_id hid
        (hcx.mono fun y hy => Λ.symm.continuous.continuousAt.comp hy))
    have hde : e * d = 1 := eq_of_hasLocalDegreeOn hcomp h1
    rw [sign_neg hneg]
    obtain rfl | rfl := Int.isUnit_iff.1 (IsUnit.of_mul_eq_one_right e hde)
    · exfalso
      let a : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
        ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
      have hL' : HasFDerivAt g L (a.symm (a x)) := by rwa [a.symm_apply_apply]
      refine not_isOrientationPreservingAt_of_hasFDerivAt (a.hasFDerivAt.comp (a x)
        (hL'.comp (a x) a.symm.hasFDerivAt)) ?_
        (((hasLocalDegreeOn_one_iff hW hx hc hg).1 hd).conj a)
      exact (LinearMap.det_conj (L : E →ₗ[ℝ] E) a.toLinearEquiv).trans_lt hneg
    · exact hd
  · rw [sign_pos hpos]
    exact (hasLocalDegreeOn_one_iff hW hx hc hg).2
      (isOrientationPreservingAt_of_hasFDerivAt hL hcx hpos)

/-- **Degree zero.**  If the map misses, near `x`, an open ray that begins at its value at `x`, its
local degree at `x` is zero. -/
theorem hasLocalDegreeOn_zero (hW : IsOpen W) (hx : x ∈ W) (hc : ContinuousOn g W)
    (hg : ∀ y ∈ W, g y = g x → y = x) {v : E}
    (h : ∀ y ∈ W, ∀ s : ℝ, 0 < s → g y ≠ g x + s • v) : HasLocalDegreeOn g W x 0 := by
  refine ⟨hW, hx, hc, hg, ?_⟩
  rw [zero_smul]
  let f : C(W, E) := ⟨W.domRestrict g, hc.domRestrict⟩
  let k : C(W, E) := ⟨fun y => W.domRestrict g y - v, hc.domRestrict.sub continuous_const⟩
  have hf : MapsTo f {⟨x, hx⟩}ᶜ {g x}ᶜ := fun y hy hyx => hy (Subtype.ext (hg y y.2 hyx))
  have hk : ∀ y, k y ∈ ({g x}ᶜ : Set E) := fun y hy =>
    h y y.2 1 one_pos (by rw [one_smul]; exact eq_add_of_sub_eq hy)
  let H : C(W × unitInterval, E) := ⟨fun z => W.domRestrict g z.1 - (z.2 : ℝ) • v,
    (hc.domRestrict.comp continuous_fst).sub
      ((continuous_subtype_val.comp continuous_snd).smul continuous_const)⟩
  have h₁ := SpineCalculus.relativeHomology_map_eq_of_homotopy ℤ hf (fun y _ => hk y) H
    (fun y => by simp [H, f]) (fun y => by simp [H, k]) (fun y hy t hyt => ?_) (finrank ℝ E)
  · exact h₁.trans (relativeHomology.map_eq_zero_of_mapsTo ℤ k _ _ (mapsTo_univ _ _) _
      (fun y _ => hk y) _)
  · rcases t.2.1.eq_or_lt with h0 | h0
    · exact hy (Subtype.ext (hg y y.2 (by simpa [H, ← h0] using hyt)))
    · exact h y y.2 t h0 (eq_add_of_sub_eq hyt)

/-- **Value.**  The absolute value on the real line has the local degree `0` at zero. -/
theorem hasLocalDegreeOn_abs : HasLocalDegreeOn (fun y : ℝ => |y|) univ 0 0 :=
  hasLocalDegreeOn_zero isOpen_univ (mem_univ _) continuous_abs.continuousOn
    (fun y _ h => by simpa using h) (v := -1) fun y _ s hs h => by
      have := abs_nonneg y
      simp only [abs_zero, zero_add, smul_eq_mul] at h
      linarith

/-- The power map of the punctured plane multiplies its first homology by the exponent, since the
punctured plane deforms onto the circle. -/
theorem homologyMap_pow (k : ℕ) {f : C(({0}ᶜ : Set ℂ), ({0}ᶜ : Set ℂ))}
    (hf : ∀ z, (f z : ℂ) = z ^ k) :
    HomologicalComplex.homologyMap (singularChainMap ℤ f) 1 = (k : ℤ) • 𝟙 _ := by
  have hn : ∀ z : ({0}ᶜ : Set ℂ), ‖(z : ℂ)‖ ≠ 0 := fun z => norm_ne_zero_iff.2 z.2
  let i : C(Circle, ({0}ᶜ : Set ℂ)) :=
    ⟨fun u => ⟨u, u.coe_ne_zero⟩, continuous_subtype_val.subtype_mk _⟩
  have hs : ∀ z : ({0}ᶜ : Set ℂ), (z : ℂ) / ‖(z : ℂ)‖ ∈ Submonoid.unitSphere ℂ := fun z => by
    simp [Submonoid.unitSphere, hn z]
  have hc : Continuous fun z : ({0}ᶜ : Set ℂ) => (z : ℂ) / ‖(z : ℂ)‖ :=
    continuous_subtype_val.div (by fun_prop) fun z => by exact_mod_cast hn z
  let r : C(({0}ᶜ : Set ℂ), Circle) := ⟨fun z => ⟨z / ‖(z : ℂ)‖, hs z⟩, hc.subtype_mk hs⟩
  let p : C(Circle, Circle) := ⟨fun u => u ^ (k : ℤ), continuous_zpow _⟩
  have hir : (i.comp r).Homotopic (ContinuousMap.id _) := by
    have hc : ∀ q : unitInterval × ({0}ᶜ : Set ℂ),
        0 < (1 - (q.1 : ℝ)) / ‖(q.2 : ℂ)‖ + q.1 := fun q => by
      have h := norm_pos_iff.2 q.2.2
      rcases q.1.2.1.eq_or_lt with h0 | h0
      · rw [← h0]
        simpa using h
      · have := div_nonneg (sub_nonneg.2 q.1.2.2) h.le
        positivity
    refine ⟨⟨⟨fun q => ⟨(((1 - (q.1 : ℝ)) / ‖(q.2 : ℂ)‖ + q.1 : ℝ) : ℂ) * q.2,
      mul_ne_zero (by exact_mod_cast (hc q).ne') q.2.2⟩, ?_⟩, fun z => ?_, fun z => ?_⟩⟩
    · refine Continuous.subtype_mk ?_ _
      have : Continuous fun q : unitInterval × ({0}ᶜ : Set ℂ) =>
          (1 - (q.1 : ℝ)) / ‖(q.2 : ℂ)‖ :=
        Continuous.div (by fun_prop) (by fun_prop) fun q => hn q.2
      fun_prop
    · refine Subtype.ext ?_
      change ((((1 - (0 : ℝ)) / ‖(z : ℂ)‖ + 0 : ℝ) : ℂ) * z) = z / ‖(z : ℂ)‖
      simp [div_eq_inv_mul]
    · exact Subtype.ext (by simp)
  have hfi : f.comp i = i.comp p := ContinuousMap.ext fun u =>
    Subtype.ext ((hf _).trans (Circle.coe_pow u k).symm)
  have hp : HomologicalComplex.homologyMap (singularChainMap ℤ p) 1 = (k : ℤ) • 𝟙 _ := by
    ext a
    exact Hurewicz.circle_zpow_map ULift.moduleEquiv k a
  have h := AlgebraicTopology.homologyMap_singularChainMap_eq_of_homotopic ℤ hir 1
  rw [singularChainMap_comp, singularChainMap_id, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_id] at h
  have h' := congrArg (fun c => HomologicalComplex.homologyMap (singularChainMap ℤ c) 1) hfi
  simp only [singularChainMap_comp, HomologicalComplex.homologyMap_comp, hp] at h'
  rw [← Category.id_comp (HomologicalComplex.homologyMap (singularChainMap ℤ f) 1), ← h,
    Category.assoc, h', Preadditive.zsmul_comp, Category.id_comp, Preadditive.comp_zsmul]

/-- **Value.**  The power map of the plane multiplies the local homology at zero by the exponent. -/
theorem localHomologyMap_pow {k : ℕ} (hk : k ≠ 0) :
    localHomologyMap ⟨fun z : ℂ => z ^ k, continuous_pow k⟩ 0 0
      (fun _ h => (pow_eq_zero_iff hk).1 h) 2 = (k : ℤ) • 𝟙 _ := by
  have hm : MapsTo (⟨fun z : ℂ => z ^ k, continuous_pow k⟩ : C(ℂ, ℂ)) {0}ᶜ {0}ᶜ :=
    fun y hy h => hy ((pow_eq_zero_iff hk).1 h)
  have h := relativeHomology.boundary_naturality ℤ _ (subset_univ {0}ᶜ) (subset_univ {0}ᶜ)
    (mapsTo_univ _ _) hm 1
  rw [homologyMap_pow k fun _ => rfl, Preadditive.comp_zsmul, Category.comp_id] at h
  ext a
  have h0 : (relativeHomology.boundary ℤ (univ : Set ℂ) {0}ᶜ (subset_univ _) 1).hom
      ((localHomologyMap ⟨fun z : ℂ => z ^ k, continuous_pow k⟩ 0 0
        (fun _ h => (pow_eq_zero_iff hk).1 h) 2).hom a - (k : ℤ) • a) = 0 := by
    rw [map_sub, map_zsmul, sub_eq_zero]
    exact (congrArg (fun m => m.hom a) h).symm
  obtain ⟨x, hx⟩ := (relativeHomology.boundary_eq_zero_iff ℤ _ _ _ 1 _).1 h0
  have : ContractibleSpace (univ : Set ℂ) := convex_univ.contractibleSpace univ_nonempty
  have hz : Limits.IsZero ((singularChainComplexB ℤ (univ : Set ℂ)).homology 2) :=
    isZero_singularHomologyFunctor_of_contractibleSpace (C := ModuleCat ℤ)
      (ModuleCat.of ℤ (ULift ℤ)) two_ne_zero _
  rw [(ModuleCat.isZero_iff_subsingleton.1 hz).elim x 0, map_zero] at hx
  exact sub_eq_zero.1 hx.symm

/-- **Value.**  The map `z ↦ z ^ k`, `k ≠ 0`, of the plane has the local degree `k` at zero. -/
theorem hasLocalDegreeOn_pow {k : ℕ} (hk : k ≠ 0) :
    HasLocalDegreeOn (fun z : ℂ => z ^ k) univ 0 k := by
  have h0 : (0 : ℂ) ^ k = 0 := zero_pow hk
  have key : ∀ (q : ℂ) (_ : q = 0)
      (h₁ : ∀ z : (univ : Set ℂ), (z : ℂ) ^ k = q → z = ⟨0, mem_univ _⟩)
      (h₂ : ∀ z : ℂ, z + (q - 0) = q → z = 0),
      localHomologyMap ⟨fun z : (univ : Set ℂ) => (z : ℂ) ^ k, by fun_prop⟩ ⟨0, mem_univ _⟩ q h₁ 2 =
        (k : ℤ) • (localHomologyMap ⟨Subtype.val, continuous_subtype_val⟩
          (⟨0, mem_univ _⟩ : (univ : Set ℂ)) 0 (fun _ h => Subtype.ext h) 2 ≫
        localHomologyMap ⟨fun z => z + (q - 0), by fun_prop⟩ 0 q h₂ 2) := by
    rintro _ rfl h₁ h₂
    have e : localHomologyMap ⟨fun z : ℂ => z + (0 - 0), by fun_prop⟩ 0 0 h₂ 2 = 𝟙 _ := by
      refine (relativeHomology.map_congr ℤ (g := ContinuousMap.id ℂ) (ContinuousMap.ext fun z => ?_)
        _ _ _ _ (mapsTo_univ _ _) (mapsTo_id _) 2).trans (relativeHomology.map_id ℤ _ _ _ 2)
      simp
    rw [e, Category.comp_id, ← localHomologyMap_comp (f := ⟨Subtype.val, continuous_subtype_val⟩)
      (k := ⟨fun z : ℂ => z ^ k, continuous_pow k⟩) (fun _ => rfl) (fun _ h => Subtype.ext h)
      (fun _ h => (pow_eq_zero_iff hk).1 h), localHomologyMap_pow hk, Preadditive.comp_zsmul,
      Category.comp_id]
  refine ⟨isOpen_univ, mem_univ _, (continuous_pow k).continuousOn, fun z _ h =>
    (pow_eq_zero_iff hk).1 (h.trans h0), ?_⟩
  rw [Complex.finrank_real_complex]
  exact key _ h0 _ _

end ComparisonTheorems.LocalDegree.Sanity
