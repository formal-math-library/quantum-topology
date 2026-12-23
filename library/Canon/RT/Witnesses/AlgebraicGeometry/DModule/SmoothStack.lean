import Canon.AlgebraicGeometry.DModule.SmoothStack
import Canon.AlgebraicGeometry.DModule.SmoothStack.Sanity

noncomputable section

open CategoryTheory Opposite Polynomial

namespace RT.Witnesses.AlgebraicGeometry.DModule.SmoothStack

open Algebra.OmegaComplex _root_.AlgebraicGeometry

variable {k A B : Type} [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- An isomorphism onto `f_·` along a surjective ring map is a universal arrow. -/
theorem existsUnique_of_iso {φ : B →ₐ[k] A} (hφ : Function.Surjective φ)
    {F : _root_.Algebra.OmegaComplex k B} {G : _root_.Algebra.OmegaComplex k A}
    (e : F ≅ (pushforward φ).obj G) (G' : _root_.Algebra.OmegaComplex k A)
    (g : F ⟶ (pushforward φ).obj G') :
    ∃! h : G ⟶ G', e.hom ≫ (pushforward φ).map h = g := by
  have hinv : ∀ i (y : G.X i), (Hom.f e.hom i).hom ((Hom.f e.inv i).hom y) = y := fun i y => by
    have h := congrArg (fun α : (pushforward φ).obj G ⟶ (pushforward φ).obj G =>
      (Hom.f α i).hom y) e.inv_hom_id
    exact h
  have hinv' : ∀ i (x : F.X i), (Hom.f e.inv i).hom ((Hom.f e.hom i).hom x) = x := fun i x => by
    have h := congrArg (fun α : F ⟶ F => (Hom.f α i).hom x) e.hom_inv_id
    exact h
  refine ⟨⟨fun i => ModuleCat.ofHom
    { toFun := fun y => (Hom.f g i).hom ((Hom.f e.inv i).hom y)
      map_add' := fun y y' => by
        exact (congrArg (Hom.f g i).hom (map_add (Hom.f e.inv i).hom y y')).trans
          (map_add _ _ _)
      map_smul' := fun a y => by
        obtain ⟨b, rfl⟩ := hφ a
        have h1 := (Hom.f e.inv i).hom.map_smul b y
        have h2 := (Hom.f g i).hom.map_smul b ((Hom.f e.inv i).hom y)
        exact (congrArg (Hom.f g i).hom h1).trans h2 },
    fun i y => ?_⟩, ?_, fun h hh => ?_⟩
  · change (Hom.f g (i + 1)).hom ((Hom.f e.inv (i + 1)).hom (G.d i y)) =
      G'.d i ((Hom.f g i).hom ((Hom.f e.inv i).hom y))
    exact (congrArg (Hom.f g (i + 1)).hom (Hom.comm e.inv i y)).trans (Hom.comm g i _)
  · refine Hom.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    change (Hom.f g i).hom ((Hom.f e.inv i).hom ((Hom.f e.hom i).hom x)) = _
    rw [hinv']
  · refine Hom.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun y => ?_))
    have := congrArg (fun α => (Hom.f α i).hom ((Hom.f e.inv i).hom y)) hh
    change (Hom.f h i).hom ((Hom.f e.hom i).hom ((Hom.f e.inv i).hom y)) = _ at this
    rw [hinv] at this
    exact this

/-- The translation `x ↦ x + t` of `𝔸¹_ℚ`, on coordinate rings. -/
def shift (t : ℚ) : ℚ[X] →ₐ[ℚ] ℚ[X] := aeval (Polynomial.X + C t)

/-- `shift t p = p(x + t)`. -/
theorem shift_apply (t : ℚ) (p : ℚ[X]) : shift t p = p.comp (Polynomial.X + C t) :=
  (comp_eq_aeval).symm

/-- `shift 0 = id`. -/
theorem shift_zero_apply (p : ℚ[X]) : shift 0 p = p := by simp [shift_apply]

/-- `shift s ∘ shift t = shift (s + t)`. -/
theorem shift_shift (s t : ℚ) (p : ℚ[X]) : shift s (shift t p) = shift (s + t) p := by
  simp only [shift_apply, comp_assoc, add_comp, X_comp, C_comp, C_add]
  ring_nf

/-- `d/dx` commutes with translations. -/
theorem derivative_shift (t : ℚ) (p : ℚ[X]) :
    derivative (shift t p) = shift t (derivative p) := by
  simp [shift_apply, derivative_comp]

/-- Translations are surjective. -/
theorem shift_surjective (t : ℚ) : Function.Surjective (shift t) :=
  fun p => ⟨shift (-t) p, by rw [shift_shift, add_neg_cancel, shift_zero_apply]⟩

/-- The position of a chart, `0 ↦ 0`, `1 ↦ 1`. -/
def pos : Fin 2 → ℚ := ![0, 1]

/-- The site `0 ⟶ 1` of two copies of `𝔸¹_ℚ`, transition `x ↦ x + 1`. -/
def translationSite : (Fin 2)ᵒᵖ ⥤ CommAlgCat.{0} ℚ where
  obj _ := CommAlgCat.of ℚ ℚ[X]
  map {a b} _ := CommAlgCat.ofHom (shift (pos a.unop - pos b.unop))
  map_id a := CommAlgCat.hom_ext (AlgHom.ext fun p => by
    change shift _ p = p
    rw [sub_self, shift_zero_apply])
  map_comp {a b c} f g := CommAlgCat.hom_ext (AlgHom.ext fun p => by
    change shift _ p = shift _ (shift _ p)
    rw [shift_shift]
    ring_nf)

/-- An action of the translations `x ↦ x + t` of `𝔸¹_ℚ` on an Ω-complex on `𝔸¹_ℚ`. -/
structure TranslationData (F : Algebra.OmegaComplex ℚ ℚ[X]) where
  τ (t : ℚ) (i : ℤ) : F.X i →+ F.X i
  τ_smul (t : ℚ) (i : ℤ) (a : ℚ[X]) (x : F.X i) : τ t i (a • x) = shift t a • τ t i x
  τ_zero (i : ℤ) (x : F.X i) : τ 0 i x = x
  τ_τ (s t : ℚ) (i : ℤ) (x : F.X i) : τ s i (τ t i x) = τ (s + t) i x
  τ_d (t : ℚ) (i : ℤ) (x : F.X i) : τ t (i + 1) (F.d i x) = F.d i (τ t i x)

namespace TranslationData

variable {F : Algebra.OmegaComplex ℚ ℚ[X]} (T : TranslationData F)

/-- The translation as a morphism into `f_·`. -/
def hom (t : ℚ) : F ⟶ (pushforward (shift t)).obj F :=
  ⟨fun i => ModuleCat.semilinearMapAddEquiv (shift t).toRingHom (F.X i) (F.X i)
    { toFun := T.τ t i
      map_add' := map_add _
      map_smul' := T.τ_smul t i },
    fun i x => T.τ_d t i x⟩

/-- The inverse translation. -/
def inv (t : ℚ) : (pushforward (shift t)).obj F ⟶ F :=
  ⟨fun i => ModuleCat.ofHom (X := (ModuleCat.restrictScalars (shift t).toRingHom).obj (F.X i))
    (Y := F.X i)
    { toFun := fun x => T.τ (-t) i x
      map_add' := fun x y => map_add (T.τ (-t) i) x y
      map_smul' := fun a x => by
        have h := T.τ_smul (-t) i (shift t a) x
        rw [shift_shift, neg_add_cancel, shift_zero_apply] at h
        exact h },
    fun i x => T.τ_d (-t) i x⟩

/-- The translation as an isomorphism onto `f_·`. -/
def iso (t : ℚ) : F ≅ (pushforward (shift t)).obj F where
  hom := TranslationData.hom T t
  inv := TranslationData.inv T t
  hom_inv_id := Hom.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun x => by
    change T.τ (-t) i (T.τ t i x) = x
    rw [T.τ_τ, neg_add_cancel, T.τ_zero]))
  inv_hom_id := Hom.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun x => by
    change T.τ t i (T.τ (-t) i x) = x
    exact (T.τ_τ t (-t) i x).trans
      ((congrArg (fun s => T.τ s i x) (add_neg_cancel t)).trans (T.τ_zero i x))))

/-- Translations are bijective. -/
theorem bijective (s : ℚ) (i : ℤ) : Function.Bijective (T.τ s i) :=
  Function.bijective_iff_has_inverse.mpr ⟨T.τ (-s) i,
    fun x => (T.τ_τ _ _ i x).trans ((congrArg (fun r => T.τ r i x) (neg_add_cancel s)).trans
      (T.τ_zero i x)),
    fun x => (T.τ_τ _ _ i x).trans ((congrArg (fun r => T.τ r i x) (add_neg_cancel s)).trans
      (T.τ_zero i x))⟩

end TranslationData

/-- The morphism `0 ⟶ 1` of the site `Fin 2`. -/
abbrev zeroOne : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

/-- On `Fin 2` with the dense topology, a presheaf of sets is a sheaf as soon as its
restriction along `0 ⟶ 1` is bijective (the one non-trivial covering sieve is `{0 ⟶ 1}`). -/
theorem isSheaf_dense_finTwo (P : (Fin 2)ᵒᵖ ⥤ Type*)
    (h : Function.Bijective (P.map zeroOne.op)) :
    Presieve.IsSheaf GrothendieckTopology.dense P := by
  intro X S hS
  rw [GrothendieckTopology.dense_covering] at hS
  by_cases hid : S (𝟙 X)
  · rw [Sieve.id_mem_iff_eq_top.mp hid]
    exact Presieve.isSheafFor_top P
  have hX : X = 1 := by
    fin_cases X
    · exfalso
      obtain ⟨Z, g, hg⟩ := hS (𝟙 (0 : Fin 2))
      fin_cases Z
      · exact hid (Subsingleton.elim (g ≫ 𝟙 _) (𝟙 _) ▸ hg)
      · exact absurd (leOfHom g) (by decide)
    · rfl
  subst hX
  have he : S zeroOne := by
    obtain ⟨Z, g, hg⟩ := hS zeroOne
    fin_cases Z
    · exact Subsingleton.elim (g ≫ zeroOne) zeroOne ▸ hg
    · exact absurd (leOfHom g) (by decide)
  have hf : ∀ {Y : Fin 2} (f : Y ⟶ 1), S f → ∃ hY : Y = 0, f = hY ▸ zeroOne := by
    intro Y f hfS
    fin_cases Y
    · exact ⟨rfl, Subsingleton.elim _ _⟩
    · exact absurd (Subsingleton.elim f (𝟙 _) ▸ hfS) hid
  intro x _
  refine ⟨(Function.surjInv h.2) (x zeroOne he), fun Y f hfS => ?_, fun t ht => ?_⟩
  · obtain ⟨rfl, rfl⟩ := hf f hfS
    exact Function.surjInv_eq h.2 _
  · apply h.1
    rw [ht zeroOne he, Function.surjInv_eq h.2]

/-- `F` on the chart `U` of the translation site. -/
def onChart (F : Algebra.OmegaComplex ℚ ℚ[X]) (U : Fin 2) :
    Algebra.OmegaComplex ℚ (translationSite.obj (op U)) := F

/-- The restriction along `f : V ⟶ U`, the translation by `U - V`. -/
def resOn {F : Algebra.OmegaComplex ℚ ℚ[X]} (T : TranslationData F) {U V : Fin 2}
    (f : V ⟶ U) :
    onChart F U ⟶ (pushforward (translationSite.map f.op).hom).obj (onChart F V) :=
  T.hom (pos U - pos V)

/-- `resOn` on elements. -/
theorem resOn_apply {F : Algebra.OmegaComplex ℚ ℚ[X]} (T : TranslationData F) {U V : Fin 2}
    (f : V ⟶ U) (i : ℤ) (x : (onChart F U).X i) :
    (Hom.f (resOn T f) i).hom x = T.τ (pos U - pos V) i x := rfl

/-- `resOn` is a universal arrow. -/
theorem resOn_universal {F : Algebra.OmegaComplex ℚ ℚ[X]} (T : TranslationData F) {U V : Fin 2}
    (f : V ⟶ U) (G : Algebra.OmegaComplex ℚ (translationSite.obj (op V)))
    (g : onChart F U ⟶ (pushforward (translationSite.map f.op).hom).obj G) :
    ∃! h : onChart F V ⟶ G,
      resOn T f ≫ (pushforward (translationSite.map f.op).hom).map h = g :=
  existsUnique_of_iso (shift_surjective _) (T.iso _) G g

/-- A translation-equivariant Ω-complex on `𝔸¹_ℚ`, on the site `0 ⟶ 1` with
transition `x ↦ x + 1` and the dense topology; the restriction is the translation. -/
def translationObj {F : Algebra.OmegaComplex ℚ ℚ[X]} (T : TranslationData F) :
    _root_.AlgebraicGeometry.OmegaComplex ℚ GrothendieckTopology.dense translationSite where
  obj := onChart F
  res := resOn T
  res_id U i x := (congrArg (fun t => T.τ t i x) (sub_self (pos U))).trans (T.τ_zero i x)
  res_comp {U V W} f g i x :=
    (congrArg (fun t => T.τ t i x)
      (by ring : pos U - pos W = (pos V - pos W) + (pos U - pos V))).trans
        (T.τ_τ _ _ i x).symm
  res_universal := resOn_universal T
  isSheaf i := isSheaf_dense_finTwo _ (T.bijective _ i)

/-- `⊤` and `⊥` are translation-stable. -/
theorem shift_mem {S : Submodule ℚ[X] ℚ[X]} (hS : S = ⊤ ∨ S = ⊥) (t : ℚ) {p : ℚ[X]}
    (hp : p ∈ S) : shift t p ∈ S := by
  rcases hS with rfl | rfl
  · trivial
  · rw [Submodule.mem_bot] at hp ⊢
    rw [hp, map_zero]

/-- Translation on a term `S ⊆ ℚ[x]` that is `⊤` or `⊥`. -/
def shiftOn {S : Submodule ℚ[X] ℚ[X]} (hS : S = ⊤ ∨ S = ⊥) (t : ℚ) : S →+ S where
  toFun x := ⟨shift t x.1, shift_mem hS t x.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- Each de Rham term is `⊤` or `⊥`. -/
theorem deRhamSupport_top_or_bot (i : ℤ) : deRhamSupport i = ⊤ ∨ deRhamSupport i = ⊥ := by
  unfold deRhamSupport; split_ifs <;> simp

/-- Each term of `σ^{≥1}` is `⊤` or `⊥`. -/
theorem hodgeOneSupport_top_or_bot (i : ℤ) :
    hodgeOneSupport i = ⊤ ∨ hodgeOneSupport i = ⊥ := by
  unfold hodgeOneSupport; split_ifs <;> simp

/-- Translations act on `Ω^·(𝔸¹_ℚ)`, `p(x) ↦ p(x + t)` (and
`p dx ↦ p(x + t) dx`). -/
def deRhamTranslation : TranslationData Algebra.OmegaComplex.deRham where
  τ t i := shiftOn (deRhamSupport_top_or_bot i) t
  τ_smul t i a x := Subtype.ext (map_mul (shift t) a x.1)
  τ_zero i x := Subtype.ext (shift_zero_apply x.1)
  τ_τ s t i x := Subtype.ext (shift_shift s t x.1)
  τ_d t i := by
    change ∀ x : deRhamSupport i, shiftOn _ t (deRhamD i x) = deRhamD i (shiftOn _ t x)
    intro x
    by_cases h : i = 0
    · subst h
      apply Subtype.ext
      change shift t (deRhamD 0 x).1 = (deRhamD 0 _).1
      rw [deRhamD_zero_apply, deRhamD_zero_apply]
      exact (derivative_shift t x.1).symm
    · rw [deRhamD_of_ne h, deRhamD_of_ne h, map_zero]

/-- Translations act on `σ^{≥1} Ω^·(𝔸¹_ℚ)`. -/
def hodgeOneTranslation : TranslationData Algebra.OmegaComplex.hodgeOne where
  τ t i := shiftOn (hodgeOneSupport_top_or_bot i) t
  τ_smul t _ a x := Subtype.ext (map_mul (shift t) a x.1)
  τ_zero _ x := Subtype.ext (shift_zero_apply x.1)
  τ_τ s t _ x := Subtype.ext (shift_shift s t x.1)
  τ_d _ _ _ := map_zero _

/-- The de Rham complex `Ω^·_Y` of the smooth variety `Y = 𝔸¹_ℚ` (BD §7.2: `Ω_Y` itself) as an
Ω-complex on `Y` (BD §7.3.1), read on the smooth site with two affine charts `U₁ = Y` and
`U₀ = 𝔸¹_ℚ`, the chart map `U₀ → U₁` being the translation `x ↦ x + 1` (an isomorphism, hence
a smooth covering; `O(U₁) → O(U₀)` is `p(x) ↦ p(x + 1)`), with the dense topology, in which
`{U₀ → U₁}` covers `U₁`. On each chart the term is `ℚ[x]` in degree `0` and `Ω¹ = ℚ[x] dx` in
degree `1` with `d = d/dx`; the restriction is the pull-back of forms along the translation,
`p ↦ p(x + 1)`, `p dx ↦ p(x + 1) dx`; it is Cartesian (an isomorphism onto `f_·`), and the
terms are sheaves (the restriction along the covering is bijective). -/
def deRhamTranslationSite :
    _root_.AlgebraicGeometry.OmegaComplex ℚ GrothendieckTopology.dense translationSite :=
  translationObj deRhamTranslation

/-- `σ^{≥1} Ω^·_Y = Ω¹_Y[-1]` on the translation site of `Y = 𝔸¹_ℚ`. -/
def hodgeOneTranslationSite :
    _root_.AlgebraicGeometry.OmegaComplex ℚ GrothendieckTopology.dense translationSite :=
  translationObj hodgeOneTranslation

/-- The morphism of Ω-complexes `σ^{≥1} Ω^·_Y ↪ Ω^·_Y` on the smooth variety `Y = 𝔸¹_ℚ` (the
first step of the Hodge filtration of the de Rham complex, BD §7.2), read on the two-chart
translation site: on each chart the identity of `Ω¹ = ℚ[x] dx` in degree `1`, zero elsewhere;
it commutes with the translation restrictions. -/
def hodgeTranslationIncl :
    _root_.AlgebraicGeometry.OmegaComplex.Hom hodgeOneTranslationSite deRhamTranslationSite where
  app _ := hodgeOneInclusion
  naturality _ := Hom.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

/-- The transition of the translation site is not the identity: `x ↦ x + 1`. -/
theorem translationSite_map_X :
    (translationSite.map zeroOne.op).hom Polynomial.X = Polynomial.X + 1 := by
  change shift (pos 1 - pos 0) Polynomial.X = (Polynomial.X + 1 : ℚ[X])
  simp [shift_apply, pos]

/-- The restriction of `deRhamTranslationSite` sends `x` to `x + 1`. -/
theorem deRhamTranslationSite_res_X :
    ((Hom.f (deRhamTranslationSite.res zeroOne) 0).hom
      ⟨Polynomial.X, by simp [deRhamSupport]⟩).1 = Polynomial.X + 1 := by
  change shift _ Polynomial.X = _
  simp [shift_apply, pos]

/-- `hodgeTranslationIncl` is nonzero: on the chart `U₁` it sends `dx` to `dx`. -/
theorem hodgeTranslationIncl_one :
    ((Hom.f (hodgeTranslationIncl.app 1) 1).hom ⟨1, by simp [hodgeOneSupport]⟩).1 = 1 :=
  rfl

end RT.Witnesses.AlgebraicGeometry.DModule.SmoothStack
