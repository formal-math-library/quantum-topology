import Canon.CobordismLurie.AnyUniverse.Proofs.Reflect.Spaces
import Canon.Lemmas.HigherCat.PathArrow

/-!
# Homotopy fibre products with two paths

For maps `f : X ⟶ Z` and `g : Y ⟶ Z` of simplicial sets, points of `X` and `Y` with paths from their
images to a common point of `Z` form a homotopy fibre product.  It is functorial, its lift to a
larger universe is the same construction for the lifted maps, and it receives the homotopy fibre of
`f` over the image of a point of `Y`, compatibly with both.

## Main definitions

* `StandardForms.AnySize.twoPathPullback f g`, with `twoPathPullback.map`.
* `StandardForms.AnySize.twoPathPullback.ofFibre f w`: the comparison with homotopy fibres.
* `StandardForms.AnySize.twoPathPullback.uliftMap f g`: the comparison with the lift.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory HigherCat CobordismLurie.AnyUniverse

noncomputable section

namespace StandardForms.AnySize

section Functoriality

variable {K K' P P' X Y Z X' Y' Z' : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}

/-- A map to a homotopy fibre product factors through a map of such when its components do. -/
theorem exists_comp_hoPullback_map {α : X ⟶ X'} {β : Y ⟶ Y'} {γ : Z ⟶ Z'} (hγ : Mono γ)
    (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') (s : K ⟶ hoPullback f' g')
    {a : K ⟶ X} {b : K ⟶ Y} {p : K ⟶ pathSpace Z} (ha : a ≫ α = s ≫ hoPullback.fst _ _)
    (hb : b ≫ β = s ≫ hoPullback.snd _ _)
    (hp : p ≫ (ihom Δ[1]).map γ = s ≫ hoPullback.path _ _) :
    ∃ s' : K ⟶ hoPullback f g, s' ≫ hoPullback.map α β γ hf hg = s := by
  have h₀ : a ≫ f = p ≫ pathSpace.ev Z 0 := by
    rw [← cancel_mono γ, Category.assoc, Category.assoc, hf, ← pathSpace.map_ev, reassoc_of% ha,
      reassoc_of% hp, hoPullback.condition₀]
  have h₁ : b ≫ g = p ≫ pathSpace.ev Z 1 := by
    rw [← cancel_mono γ, Category.assoc, Category.assoc, hg, ← pathSpace.map_ev, reassoc_of% hb,
      reassoc_of% hp, hoPullback.condition₁]
  exact ⟨hoPullback.mk a b p h₀ h₁,
    hoPullback.hom_ext (by simp [ha]) (by simp [hb]) (by simp [hp])⟩

/-- Points of `X` and `Y` with paths from their images in `Z` to a common point. -/
abbrev twoPathPullback (f : X ⟶ Z) (g : Y ⟶ Z) : SSet.{u} :=
  hoPullback f (hoPullback.snd g (𝟙 Z))

namespace twoPathPullback

/-- The map of such spaces given by a map of the two maps. -/
abbrev map (α : X ⟶ X') (β : Y ⟶ Y') (γ : Z ⟶ Z') (hf : f ≫ γ = α ≫ f')
    (hg : g ≫ γ = β ≫ g') : twoPathPullback f g ⟶ twoPathPullback f' g' :=
  hoPullback.map α
    (hoPullback.map β γ γ hg ((Category.id_comp γ).trans (Category.comp_id γ).symm)) γ hf
    (hoPullback.map_snd _ _ _ _ _).symm

/-- Two maps to such spaces are compatible with a map between these when the three points and the
two paths are. -/
theorem comp_mk_eq_mk_comp_map {a : K ⟶ X} {b : K ⟶ Y} {c : K ⟶ Z} {p q : K ⟶ pathSpace Z}
    {ha : a ≫ f = p ≫ pathSpace.ev Z 0} {hb : b ≫ g = q ≫ pathSpace.ev Z 0}
    {hc : c ≫ 𝟙 Z = q ≫ pathSpace.ev Z 1}
    {hp : hoPullback.mk b c q hb hc ≫ hoPullback.snd g (𝟙 Z) = p ≫ pathSpace.ev Z 1}
    {a' : K' ⟶ X'} {b' : K' ⟶ Y'} {c' : K' ⟶ Z'} {p' q' : K' ⟶ pathSpace Z'}
    {ha' : a' ≫ f' = p' ≫ pathSpace.ev Z' 0} {hb' : b' ≫ g' = q' ≫ pathSpace.ev Z' 0}
    {hc' : c' ≫ 𝟙 Z' = q' ≫ pathSpace.ev Z' 1}
    {hp' : hoPullback.mk b' c' q' hb' hc' ≫ hoPullback.snd g' (𝟙 Z') = p' ≫ pathSpace.ev Z' 1}
    {k : K ⟶ K'} {α : X ⟶ X'} {β : Y ⟶ Y'} {γ : Z ⟶ Z'} (hf : f ≫ γ = α ≫ f')
    (hg : g ≫ γ = β ≫ g') (ea : k ≫ a' = a ≫ α) (eb : k ≫ b' = b ≫ β) (ec : k ≫ c' = c ≫ γ)
    (ep : k ≫ p' = p ≫ (ihom Δ[1]).map γ) (eq : k ≫ q' = q ≫ (ihom Δ[1]).map γ) :
    k ≫ hoPullback.mk a' (hoPullback.mk b' c' q' hb' hc') p' ha' hp' =
      hoPullback.mk a (hoPullback.mk b c q hb hc) p ha hp ≫ map α β γ hf hg := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · simpa using ea
  · simp only [Category.assoc, hoPullback.mk_snd, hoPullback.map_snd, hoPullback.mk_snd_assoc]
    exact hoPullback.hom_ext (by simpa using eb) (by simpa using ec) (by simpa using eq)
  · simpa using ep

/-- The homotopy fibre product with a map `c` that `b : P ⟶ Y` lifts: a point `x` of `X` with a path
to the point `c p` goes to `x` and `b p` with this path and a constant one. -/
abbrev ofFibre (f : X ⟶ Z) {b : P ⟶ Y} {c : P ⟶ Z} (w : b ≫ g = c ≫ 𝟙 Z) :
    hoPullback f c ⟶ twoPathPullback f g :=
  hoPullback.map (𝟙 X) (hoPullback.lift w) (𝟙 Z)
    ((Category.comp_id f).trans (Category.id_comp f).symm)
    ((Category.comp_id c).trans (hoPullback.lift_snd w).symm)

/-- The comparison with homotopy fibres is natural. -/
theorem map_comp_ofFibre {α : X ⟶ X'} {β : Y ⟶ Y'} {γ : Z ⟶ Z'} (hf : f ≫ γ = α ≫ f')
    (hg : g ≫ γ = β ≫ g') {b : P ⟶ Y} {c : P ⟶ Z} {b' : P' ⟶ Y'} {c' : P' ⟶ Z'} {t : P ⟶ P'}
    (hb : b ≫ β = t ≫ b') (hc : c ≫ γ = t ≫ c') (w : b ≫ g = c ≫ 𝟙 Z)
    (w' : b' ≫ g' = c' ≫ 𝟙 Z') :
    hoPullback.map α t γ hf hc ≫ ofFibre f' w' =
      ofFibre f w ≫ map α β γ hf hg := by
  refine hoPullback.hom_ext (by simp) ?_ (by simp)
  simp only [Category.assoc, hoPullback.map_snd, hoPullback.map_snd_assoc, hoPullback.lift_map]
  refine congrArg (_ ≫ ·) (hoPullback.hom_ext (by simp [hb]) (by simp [hc]) ?_)
  simp only [Category.assoc, hoPullback.lift_path]
  rw [reassoc_of% hb]

end twoPathPullback

end Functoriality

namespace twoPathPullback

variable {K P X Y Z : SSet.{0}} (f : X ⟶ Z) (g : Y ⟶ Z)

/-- The points of `Y` with a path to a point of `Z`, lifted to a larger universe. -/
def startUlift : SSet.uliftFunctor.{w, 0}.obj (hoPullback g (𝟙 Z)) ⟶
    hoPullback (SSet.uliftFunctor.{w, 0}.map g) (𝟙 (SSet.uliftFunctor.{w, 0}.obj Z)) :=
  hoPullbackUlift g (𝟙 Z) ≫ hoPullback.map (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp)

/-- The lift keeps the point of `Y`. -/
theorem startUlift_fst : startUlift.{w} g ≫ hoPullback.fst _ _ =
    SSet.uliftFunctor.{w, 0}.map (hoPullback.fst _ _) := by
  simp [startUlift, hoPullbackUlift]

/-- The lift keeps the point of `Z`. -/
theorem startUlift_snd : startUlift.{w} g ≫ hoPullback.snd _ _ =
    SSet.uliftFunctor.{w, 0}.map (hoPullback.snd _ _) := by
  simp [startUlift, hoPullbackUlift]

/-- The lift keeps the path. -/
theorem startUlift_path : startUlift.{w} g ≫ hoPullback.path _ _ =
    SSet.uliftFunctor.{w, 0}.map (hoPullback.path _ _) ≫ pathUlift Z := by
  simp [startUlift, hoPullbackUlift]

/-- The lift is an isomorphism. -/
instance isIso_startUlift : IsIso (startUlift.{w} g) :=
  have := isIso_hoPullbackUlift.{w} g (𝟙 Z)
  have := hoPullback.isIso_map (f := SSet.uliftFunctor.{w, 0}.map g)
    (g := SSet.uliftFunctor.{w, 0}.map (𝟙 Z)) (f' := SSet.uliftFunctor.{w, 0}.map g)
    (g' := 𝟙 (SSet.uliftFunctor.{w, 0}.obj Z)) (𝟙 _) (𝟙 _) (𝟙 _)
  IsIso.comp_isIso' inferInstance (this _ _)

/-- The lift of the homotopy fibre product with two paths is that of the lifted maps. -/
def uliftMap : SSet.uliftFunctor.{w, 0}.obj (twoPathPullback f g) ⟶
    twoPathPullback (SSet.uliftFunctor.{w, 0}.map f) (SSet.uliftFunctor.{w, 0}.map g) :=
  hoPullbackUlift f _ ≫
    hoPullback.map (𝟙 _) (startUlift g) (𝟙 _) (by simp) (by simp [startUlift_snd])

/-- The comparison with the lift is an isomorphism. -/
theorem isIso_uliftMap : IsIso (uliftMap.{w} f g) :=
  have := isIso_hoPullbackUlift.{w} f (hoPullback.snd g (𝟙 Z))
  have := hoPullback.isIso_map (f := SSet.uliftFunctor.{w, 0}.map f)
    (g := SSet.uliftFunctor.{w, 0}.map (hoPullback.snd g (𝟙 Z)))
    (f' := SSet.uliftFunctor.{w, 0}.map f) (g' := hoPullback.snd _ _) (𝟙 _) (startUlift.{w} g) (𝟙 _)
  IsIso.comp_isIso' inferInstance (this _ _)

variable {f g}

/-- A map to the homotopy fibre product with two paths is the lift of one when the three points and
the two paths are. -/
theorem comp_mk_eq_map_comp_uliftMap {a : K ⟶ X} {b : K ⟶ Y} {c : K ⟶ Z} {p q : K ⟶ pathSpace Z}
    {ha : a ≫ f = p ≫ pathSpace.ev Z 0} {hb : b ≫ g = q ≫ pathSpace.ev Z 0}
    {hc : c ≫ 𝟙 Z = q ≫ pathSpace.ev Z 1}
    {hp : hoPullback.mk b c q hb hc ≫ hoPullback.snd g (𝟙 Z) = p ≫ pathSpace.ev Z 1}
    {K' : SSet.{w}} {a' : K' ⟶ SSet.uliftFunctor.{w, 0}.obj X}
    {b' : K' ⟶ SSet.uliftFunctor.{w, 0}.obj Y} {c' : K' ⟶ SSet.uliftFunctor.{w, 0}.obj Z}
    {p' q' : K' ⟶ pathSpace (SSet.uliftFunctor.{w, 0}.obj Z)}
    {ha' : a' ≫ SSet.uliftFunctor.{w, 0}.map f = p' ≫ pathSpace.ev _ 0}
    {hb' : b' ≫ SSet.uliftFunctor.{w, 0}.map g = q' ≫ pathSpace.ev _ 0}
    {hc' : c' ≫ 𝟙 _ = q' ≫ pathSpace.ev _ 1}
    {hp' : hoPullback.mk b' c' q' hb' hc' ≫ hoPullback.snd _ (𝟙 _) = p' ≫ pathSpace.ev _ 1}
    {k : SSet.uliftFunctor.{w, 0}.obj K ⟶ K'}
    (ea : k ≫ a' = SSet.uliftFunctor.{w, 0}.map a) (eb : k ≫ b' = SSet.uliftFunctor.{w, 0}.map b)
    (ec : k ≫ c' = SSet.uliftFunctor.{w, 0}.map c)
    (ep : k ≫ p' = SSet.uliftFunctor.{w, 0}.map p ≫ pathUlift Z)
    (eq : k ≫ q' = SSet.uliftFunctor.{w, 0}.map q ≫ pathUlift Z) :
    k ≫ hoPullback.mk a' (hoPullback.mk b' c' q' hb' hc') p' ha' hp' =
      SSet.uliftFunctor.{w, 0}.map (hoPullback.mk a (hoPullback.mk b c q hb hc) p ha hp) ≫
        uliftMap f g := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · simp [uliftMap, hoPullbackUlift, ea, ← Functor.map_comp]
  · simp only [uliftMap, hoPullbackUlift, Category.assoc, hoPullback.mk_snd,
      hoPullback.map_snd, hoPullback.mk_snd_assoc, ← Functor.map_comp_assoc]
    refine hoPullback.hom_ext ?_ ?_ ?_
    · simp [eb, startUlift_fst, ← Functor.map_comp]
    · simp [ec, startUlift_snd, ← Functor.map_comp]
    · simp [eq, startUlift_path, ← Functor.map_comp_assoc]
  · simp [uliftMap, hoPullbackUlift, ep, ← Functor.map_comp_assoc]

/-- The comparison with homotopy fibres is compatible with the lift. -/
theorem comp_ofFibre_eq_map_comp_uliftMap {b : P ⟶ Y} {c : P ⟶ Z} {P' : SSet.{w}}
    {b' : P' ⟶ SSet.uliftFunctor.{w, 0}.obj Y} {c' : P' ⟶ SSet.uliftFunctor.{w, 0}.obj Z}
    {t : SSet.uliftFunctor.{w, 0}.obj P ⟶ P'}
    (hf : SSet.uliftFunctor.{w, 0}.map f ≫ 𝟙 _ = 𝟙 _ ≫ SSet.uliftFunctor.{w, 0}.map f)
    (hb : SSet.uliftFunctor.{w, 0}.map b = t ≫ b')
    (hc : SSet.uliftFunctor.{w, 0}.map c ≫ 𝟙 _ = t ≫ c') (w : b ≫ g = c ≫ 𝟙 Z)
    (w' : b' ≫ SSet.uliftFunctor.{w, 0}.map g = c' ≫ 𝟙 _) :
    (hoPullbackUlift f c ≫ hoPullback.map (𝟙 _) t (𝟙 _) hf hc) ≫ ofFibre _ w' =
      SSet.uliftFunctor.{w, 0}.map (ofFibre f w) ≫
        uliftMap f g := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · simp [uliftMap, hoPullbackUlift, ← Functor.map_comp]
  · simp only [uliftMap, hoPullbackUlift, Category.assoc, hoPullback.map_snd,
      hoPullback.mk_snd_assoc, hoPullback.map_snd_assoc, ← Functor.map_comp_assoc]
    rw [Functor.map_comp, Category.assoc]
    refine congrArg (_ ≫ ·) (hoPullback.hom_ext ?_ ?_ ?_)
    · simp [hb, startUlift_fst, ← Functor.map_comp]
    · simp [← hc, startUlift_snd, ← Functor.map_comp]
    · rw [Category.assoc, hoPullback.lift_path, Category.assoc, startUlift_path,
        ← Functor.map_comp_assoc, hoPullback.lift_path, ← reassoc_of% hb, Functor.map_comp_assoc,
        Functor.map_comp_assoc, const_pathUlift]
  · simp [uliftMap, hoPullbackUlift, ← Functor.map_comp_assoc]

end twoPathPullback

end StandardForms.AnySize
