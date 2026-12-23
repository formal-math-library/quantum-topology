/-
Tests for the Γ-space of a spectrum.
-/
import Canon.Lemmas.Links2.GammaAdjunction.HomEquiv
import Canon.Published2.GammaSpace.OfSpectrum

/-!
# Tests for the Γ-space of a spectrum

* It is right adjoint to the spectrum of a Γ-space.
* At `⟨0⟩` it is a point.  For a spectrum that is a pointed simplicial set `Y` in level `0` and a point
  in the other levels, its value at `⟨1⟩` is `Y`.
* For an Ω-spectrum it is the part of `RepresentableGamma.mapping` given by the homotopy coherent
  maps with constant homotopies.
-/

namespace Published2.GammaSpace.OfSpectrumSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HigherCat Opposite Simplicial
  CobordismProgram RepresentableGamma functionSpectrum

universe u

/-- The Γ-space of a spectrum is right adjoint to the spectrum of a Γ-space. -/
theorem nonempty_adjunction :
    Nonempty (deloopingSpectrumSSetFunctor.{u} ⊣ ofSpectrum.{u}) :=
  ⟨GammaAdjunction.adjunction⟩

/-- The spectrum with the level `0` equal to `Y` and points in the other levels. -/
def bottom (Y : SSet.{u}) (y : 𝟙_ SSet.{u} ⟶ Y) : SSet.Spectrum.{u} where
  X
    | 0 => Y
    | _ + 1 => 𝟙_ _
  base
    | 0 => y
    | _ + 1 => 𝟙 _
  σ _ := toUnit _
  σ_base _ := toUnit_unique _ _
  σ_boundary _ := toUnit_unique _ _

/-- The spectrum of `Γ^1`. -/
abbrev sphere : SSet.Spectrum.{u} := spectrum.obj (op ((1 : ℕ) : SegalGamma))

/-- Whether a simplex of the level `0` of the spectrum of `Γ^1` is the identity of `⟨1⟩`. -/
def isOne (k : SimplexCategoryᵒᵖ) : (sphere.{u}.X 0).obj k → Bool :=
  Quot.lift (fun o => o.elim false fun h => h.down.hom.toFun (1 : Fin 2) == (1 : Fin 2)) (by
    rintro _ _ ⟨rfl, x, rfl⟩
    rfl)

theorem eq_base_or_generic {k : SimplexCategoryᵒᵖ} (x : (sphere.{u}.X 0).obj k) :
    x = (sphere.base 0).app k PUnit.unit ∨ x = generic 0 k := by
  obtain ⟨_ | h⟩ := x
  · exact Or.inl rfl
  · have h2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    obtain h1 | h1 := h2 (h.down.hom.toFun (1 : Fin 2))
    · refine Or.inl (Quot.sound ⟨rfl, ⟨InducedCategory.homMk ⟨fun _ => 0, rfl⟩⟩, congrArg some
        (ULift.ext _ _ (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun i => ?_))))⟩)
      obtain rfl | rfl := h2 i
      · exact h.down.hom.map_point
      · exact h1
    · refine Or.inr (congrArg (fun g => Quot.mk _ (some g))
        (ULift.ext _ _ (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun i => ?_)))))
      obtain rfl | rfl := h2 i
      · exact h.down.hom.map_point
      · exact h1

/-- The levels of the map from the spectrum of `Γ^1` of a simplex of `Y`. -/
def level {Y : SSet.{u}} (y : 𝟙_ SSet.{u} ⟶ Y) {k : SimplexCategoryᵒᵖ} (z : Y.obj k) (n : ℕ) :
    SSet.stdSimplex.obj k.unop ⊗ sphere.X n ⟶ (bottom Y y).X n :=
  match n with
  | 0 =>
    { app := fun l => ↾fun p =>
        if isOne l p.2 then Y.map (SSet.stdSimplex.objEquiv p.1).op z else y.app l PUnit.unit
      naturality := fun l l' θ => by
        ext ⟨κ, x⟩
        obtain rfl | rfl := eq_base_or_generic x
        · exact NatTrans.naturality_apply y θ PUnit.unit
        · exact ConcreteCategory.congr_hom
            (Y.map_comp (SSet.stdSimplex.objEquiv κ).op θ) z }
  | _ + 1 => toUnit _

/-- The map from the spectrum of `Γ^1` of a simplex of `Y`. -/
noncomputable def ofSimplex {Y : SSet.{u}} (y : 𝟙_ SSet.{u} ⟶ Y) {k : SimplexCategoryᵒᵖ}
    (z : Y.obj k) : sphere ⟶ functionSpectrum (bottom Y y) (SSet.stdSimplex.obj k.unop) :=
  ofValue (level y z)
    (fun n => by
      cases n with
      | zero =>
        ext l ⟨κ, _⟩
        rfl
      | succ n => exact toUnit_unique _ _)
    (fun n => toUnit_unique _ _)

theorem value_ofSimplex {Y : SSet.{u}} (y : 𝟙_ SSet.{u} ⟶ Y) {k : SimplexCategoryᵒᵖ} (z : Y.obj k)
    (n : ℕ) : value (ofSimplex y z) n = level y z n :=
  value_ofValue _ _ _ n

theorem bijective_eval (Y : SSet.{u}) (y : 𝟙_ SSet.{u} ⟶ Y) (k : SimplexCategoryᵒᵖ) :
    Function.Bijective fun f : ((ofSpectrum.obj (bottom Y y)).obj ((1 : ℕ) : SegalGamma)).obj k =>
      ((value f 0).app k (SSet.stdSimplex.objEquiv.symm (𝟙 k.unop), generic 0 k) : Y.obj k) := by
  constructor
  · intro f g h
    refine ext_value fun n => ?_
    cases n with
    | zero =>
      ext l ⟨κ, x⟩
      obtain rfl | rfl := eq_base_or_generic x
      · exact (value_base_apply f 0 l κ).trans (value_base_apply g 0 l κ).symm
      · have hκ : (SSet.stdSimplex.obj k.unop).map (SSet.stdSimplex.objEquiv κ).op
            (SSet.stdSimplex.objEquiv.symm (𝟙 k.unop)) = κ :=
          (congrArg SSet.stdSimplex.objEquiv.symm (Category.comp_id _)).trans
            (SSet.stdSimplex.objEquiv.symm_apply_apply κ)
        have hf (f : sphere ⟶ functionSpectrum (bottom Y y) (SSet.stdSimplex.obj k.unop)) :
            (value f 0).app l (κ, generic 0 l) = Y.map (SSet.stdSimplex.objEquiv κ).op
              ((value f 0).app k (SSet.stdSimplex.objEquiv.symm (𝟙 k.unop), generic 0 k)) := by
          refine Eq.trans ?_ (value_map f 0 (SSet.stdSimplex.objEquiv κ).op _ _)
          rw [hκ]
          rfl
        exact (hf f).trans ((congrArg _ h).trans (hf g).symm)
    | succ n => exact toUnit_unique _ _
  · intro z
    refine ⟨ofSimplex y z, ?_⟩
    exact (congrArg (fun t : SSet.stdSimplex.obj k.unop ⊗ sphere.X 0 ⟶ Y =>
      (t.app k (SSet.stdSimplex.objEquiv.symm (𝟙 k.unop), generic 0 k) : Y.obj k))
        (value_ofSimplex y z 0)).trans (ConcreteCategory.congr_hom (Y.map_id k) z)

/-- The value at `⟨0⟩` is a point.  For a pointed simplicial set `Y` in level `0` and points in the
other levels the value at `⟨1⟩` is `Y`. -/
theorem card_bottom (Y : SSet.{u}) (y : 𝟙_ SSet.{u} ⟶ Y) (k : ℕ) :
    Nat.card (((ofSpectrum.obj (bottom Y y)).obj ((0 : ℕ) : SegalGamma)) _⦋k⦌) = 1 ∧
      Nat.card (((ofSpectrum.obj (bottom Y y)).obj ((1 : ℕ) : SegalGamma)) _⦋k⦌) =
        Nat.card (Y _⦋k⦌) := by
  refine ⟨Nat.card_eq_one_iff_unique.2 ⟨⟨fun f g => ext_value fun n => ?_⟩,
    ⟨((ofSpectrum.obj (bottom Y y)).map (InducedCategory.homMk ⟨fun _ => 0, rfl⟩ :
      @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ))).app (op ⦋k⦌)
        (ofSimplex y (y.app (op ⦋k⦌) PUnit.unit))⟩⟩,
    Nat.card_congr (Equiv.ofBijective _ (bijective_eval Y y (op ⦋k⦌)))⟩
  ext l ⟨κ, x⟩
  have hx : x = ((spectrum.obj (op ((0 : ℕ) : SegalGamma))).base n).app l PUnit.unit := by
    obtain ⟨_ | h⟩ := x
    · rfl
    · exact (congrArg (fun g => Quot.mk _ (some g))
        (ULift.ext h ⟨fromZero _⟩ (eq_fromZero h.down))).trans (mk_fromZero n l)
  subst hx
  exact (value_base_apply f n l κ).trans (value_base_apply g n l κ).symm

section

variable {E E' F : SSet.Spectrum.{u}} {L L' : SSet.{u}}

/-- A map to a function spectrum as a coherent family with constant homotopies. -/
noncomputable def toCoherent (f : E ⟶ functionSpectrum F L) : CoherentSpectrumMap E F L :=
  .ofApply (fun n => (β_ _ _).hom ≫ value f n)
    (fun n => fst _ _ ≫ lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ E.σ n) ≫
      value f (n + 1))
    (fun n k κ => value_base_apply f n k κ) (fun _ _ _ _ _ => rfl)
    (fun n k x κ e => value_σ_apply f n k κ x e)
    (fun n k κ e _ => (value_σ_apply f n k κ _ e).trans
      ((congrArg (fun y => (F.σ n).app k (y, e)) (value_base_apply f n k κ)).trans
        (CoherentSpectrumMap.σ_base_apply F n k e)))
    (fun n k x κ e _ he => (value_σ_apply f n k κ x e).trans
      (CoherentSpectrumMap.σ_boundary_apply F n k _ he))

theorem toCoherent_comp_map (f : E ⟶ functionSpectrum F L) (g : L' ⟶ L) :
    toCoherent (f ≫ (functionSpectrumFunctor.obj F).map g.op) = (toCoherent f).precomp g :=
  CoherentSpectrumMap.ext_apply
    (fun n k x κ => congrArg (fun t => t.app k (κ, x)) (value_comp_map f g n))
    fun n k x κ e _ => congrArg (fun t => t.app k (κ, (E.σ n).app k (x, e)))
      (value_comp_map f g (n + 1))

theorem toCoherent_comp (g : E' ⟶ E) (f : E ⟶ functionSpectrum F L) :
    toCoherent (g ≫ f) = (toCoherent f).source g :=
  CoherentSpectrumMap.ext_apply
    (fun n k x κ => congrArg (fun t => t.app k (κ, x)) (value_comp g f n))
    fun n k x κ e _ => (congrArg (fun t => t.app k (κ, (E'.σ n).app k (x, e)))
      (value_comp g f (n + 1))).trans (congrArg (fun y => (value f (n + 1)).app k (κ, y))
        (CoherentSpectrumMap.hom_σ_apply g n k x e))

theorem toCoherent_injective : Function.Injective (toCoherent (E := E) (F := F) (L := L)) :=
  fun _ _ h => ext_value fun n => by
    ext k ⟨κ, x⟩
    exact congrArg (fun c : CoherentSpectrumMap E F L => (c.app n).app k (x, κ)) h

theorem mem_range_toCoherent {c : CoherentSpectrumMap E F L} :
    c ∈ Set.range toCoherent ↔ ∀ n, ∃ g, c.homotopy n = fst _ _ ≫ g := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨f, rfl⟩ n
    exact ⟨_, rfl⟩
  · have hσ (n k x κ e t) : (c.homotopy n).app k (((x, κ), e), t) =
        (c.app (n + 1)).app k ((E.σ n).app k (x, e), κ) := by
      obtain ⟨g, hg⟩ := h n
      rw [← c.homotopy_zero_apply, hg]
      rfl
    obtain ⟨f, hf⟩ : ∃ f : E ⟶ functionSpectrum F L, ∀ n, value f n = (β_ _ _).hom ≫ c.app n := by
      refine ⟨ofValue _ (fun n => ?_) (fun n => ?_), value_ofValue _ _ _⟩
      · ext k ⟨κ, _⟩
        exact c.app_base_apply n k κ
      · ext k ⟨κ, x, e⟩
        exact (hσ n k x κ e (intervalEnd 1 k)).symm.trans (c.homotopy_one_apply n k x κ e)
    exact ⟨f, CoherentSpectrumMap.ext_apply
      (fun n k x κ => congrArg (fun t => t.app k (κ, x)) (hf n)) fun n k x κ e t =>
        (congrArg (fun t => t.app k (κ, (E.σ n).app k (x, e))) (hf (n + 1))).trans
          (hσ n k x κ e t).symm⟩

end

/-- For an Ω-spectrum `K` the maps of spectra are those homotopy coherent maps in
`RepresentableGamma.mapping` whose homotopies are constant. -/
theorem exists_hom_mapping (K : SSet.Spectrum.OmegaSpectrum.{u}) :
    ∃ φ : ofSpectrum.obj K.obj ⟶ mapping.obj K, ∀ r k,
      Function.Injective ((φ.app r).app k) ∧
        ∀ c : CoherentSpectrumMap (spectrum.obj (op r)) K.obj (SSet.stdSimplex.obj k.unop),
          c ∈ Set.range ((φ.app r).app k) ↔ ∀ n, ∃ g, c.homotopy n = fst _ _ ≫ g :=
  ⟨{ app := fun r =>
       { app := fun _ => ↾toCoherent
         naturality := fun _ _ θ => by
           ext f
           exact toCoherent_comp_map f (SSet.stdSimplex.map θ.unop) }
     naturality := fun _ _ g => by
       ext _ f
       exact toCoherent_comp (spectrum.map g.op) f },
    fun _ _ => ⟨toCoherent_injective, fun _ => mem_range_toCoherent⟩⟩

end Published2.GammaSpace.OfSpectrumSanity
