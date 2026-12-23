import Canon.RepresentationTheory.Soergel.Diagrammatic.Standard.Printed

universe u u₁ u₂

noncomputable section

namespace CoxeterMatrix.PrintedWitness

open Module TensorProduct CategoryTheory MonoidalCategory StandardGraphs

section TwLin

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A] {W : Type u} [Group W]

/-- The morphisms `x → y`: `A` if `x = y`, `0` otherwise. -/
def homSub (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] {W : Type u} (x y : W) :
    Submodule k A where
  carrier := {a | x ≠ y → a = 0}
  add_mem' ha hb h := by rw [ha h, hb h, add_zero]
  zero_mem' _ := rfl
  smul_mem' c a ha h := by rw [ha h, smul_zero]

/-- The twisted linearization of `W` acting on `A` through `act`: objects are elements of `W`. -/
@[ext]
structure TwLin (act : W →* (A →ₐ[k] A)) where
  /-- The group element. -/
  as : W

variable {act : W →* (A →ₐ[k] A)}

instance : Category (TwLin act) where
  Hom X Y := homSub k A X.as Y.as
  id X := ⟨1, fun h ↦ (h rfl).elim⟩
  comp {X Y Z} f g := ⟨f.1 * g.1, fun h ↦ by
    by_cases hxy : X.as = Y.as
    · simp [g.2 (hxy ▸ h)]
    · simp [f.2 hxy]⟩
  id_comp _ := by apply Subtype.ext; exact one_mul _
  comp_id _ := by apply Subtype.ext; exact mul_one _
  assoc _ _ _ := by apply Subtype.ext; exact mul_assoc _ _ _

namespace TwLin

/-- The value `f ∈ A` of a morphism. -/
def v {X Y : TwLin act} (f : X ⟶ Y) : A := (show homSub k A X.as Y.as from f).1

theorem v_supp {X Y : TwLin act} (f : X ⟶ Y) (h : X.as ≠ Y.as) : v f = 0 :=
  (show homSub k A X.as Y.as from f).2 h

theorem hom_ext {X Y : TwLin act} {f g : X ⟶ Y} (h : (v f) = (v g)) : f = g := Subtype.ext h

@[simp] theorem id_val (X : TwLin act) : v (𝟙 X : X ⟶ X) = 1 := rfl

@[simp] theorem comp_val {X Y Z : TwLin act} (f : X ⟶ Y) (g : Y ⟶ Z) :
    v (f ≫ g) = (v f) * (v g) := rfl

/-- The identity-valued isomorphism between equal group elements. -/
def isoOfEq {X Y : TwLin act} (h : X.as = Y.as) : X ≅ Y where
  hom := ⟨1, fun h' ↦ (h' h).elim⟩
  inv := ⟨1, fun h' ↦ (h' h.symm).elim⟩
  hom_inv_id := hom_ext (mul_one 1)
  inv_hom_id := hom_ext (mul_one 1)

/-- The tensor product of morphisms `f ⊗ g = f · x(g)`. -/
def tensorHom' {X₁ Y₁ X₂ Y₂ : TwLin act} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (⟨X₁.as * X₂.as⟩ : TwLin act) ⟶ ⟨Y₁.as * Y₂.as⟩ :=
  ⟨(v f) * act X₁.as (v g), fun h ↦ by
    by_cases h₁ : X₁.as = Y₁.as
    · have h₂ : X₂.as ≠ Y₂.as := fun h₂ ↦ h (by rw [h₁, h₂])
      rw [v_supp g h₂, map_zero, mul_zero]
    · rw [v_supp f h₁, zero_mul]⟩

instance : MonoidalCategory (TwLin act) where
  tensorObj X Y := ⟨X.as * Y.as⟩
  whiskerLeft X {Y₁ Y₂} g := ⟨act X.as (v g), fun h ↦ by
    rw [v_supp g (fun h' ↦ h (by rw [h'])), map_zero]⟩
  whiskerRight {X₁ X₂} f Y := ⟨(v f), fun h ↦ v_supp f (fun h' ↦ h (by rw [h']))⟩
  tensorHom f g := tensorHom' f g
  tensorUnit := ⟨1⟩
  associator X Y Z := isoOfEq (mul_assoc _ _ _)
  leftUnitor X := isoOfEq (one_mul _)
  rightUnitor X := isoOfEq (mul_one _)
  tensorHom_def {X₁ Y₁ X₂ Y₂} f g := hom_ext (by
    show (v f) * act X₁.as (v g) = (v f) * act Y₁.as (v g)
    by_cases h₁ : X₁.as = Y₁.as
    · rw [h₁]
    · rw [v_supp f h₁, zero_mul, zero_mul])
  id_tensorHom_id X Y := hom_ext (by
    show (1 : A) * act X.as 1 = 1
    rw [map_one, one_mul])
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ := hom_ext (by
    show v f₁ * act X₁.as (v f₂) * (v g₁ * act Y₁.as (v g₂)) =
      v f₁ * v g₁ * act X₁.as (v f₂ * v g₂)
    by_cases h₁ : X₁.as = Y₁.as
    · rw [h₁, map_mul]; ring
    · rw [v_supp f₁ h₁]; ring)
  whiskerLeft_id X Y := hom_ext (map_one (act X.as))
  id_whiskerRight X Y := hom_ext rfl
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := hom_ext (by
    show (v f₁) * act X₁.as (v f₂) * act (X₁.as * X₂.as) (v f₃) * 1 =
      1 * (v f₁ * act X₁.as (v f₂ * act X₂.as (v f₃)))
    rw [map_mul, AlgHom.mul_apply, map_mul]; ring)
  leftUnitor_naturality {X Y} f := hom_ext (by
    show act 1 (v f) * 1 = 1 * (v f)
    rw [map_one, AlgHom.one_apply, mul_one, one_mul])
  rightUnitor_naturality {X Y} f := hom_ext (by
    show (v f) * 1 = 1 * (v f)
    rw [mul_one, one_mul])
  pentagon W X Y Z := hom_ext (by
    show (1 : A) * (1 * act W.as 1) = 1 * 1
    rw [map_one, mul_one, mul_one])
  triangle X Y := hom_ext (by
    show 1 * act X.as 1 = 1
    rw [map_one, mul_one])

@[simp] theorem tensorObj_as (X Y : TwLin act) : (X ⊗ Y).as = X.as * Y.as := rfl

@[simp] theorem tensorUnit_as : (𝟙_ (TwLin act)).as = 1 := rfl

@[simp] theorem whiskerLeft_val (X : TwLin act) {Y Z : TwLin act} (g : Y ⟶ Z) :
    v (X ◁ g) = act X.as (v g) := rfl

instance : Preadditive (TwLin act) where
  homGroup X Y := inferInstanceAs (AddCommGroup (homSub k A X.as Y.as))
  add_comp _ _ _ _ _ _ := Subtype.ext (add_mul _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (mul_add _ _ _)

instance : Linear k (TwLin act) where
  homModule X Y := inferInstanceAs (Module k (homSub k A X.as Y.as))
  smul_comp _ _ _ c f g := Subtype.ext (smul_mul_assoc c (v f) (v g))
  comp_smul _ _ _ f c g := Subtype.ext (mul_smul_comm c (v f) (v g))

@[simp] theorem smul_val {X Y : TwLin act} (c : k) (f : X ⟶ Y) : v (c • f) = c • (v f) := rfl

instance : MonoidalPreadditive (TwLin act) where
  whiskerLeft_zero := hom_ext (map_zero _)
  zero_whiskerRight := hom_ext rfl
  whiskerLeft_add _ _ := hom_ext (map_add _ _ _)
  add_whiskerRight _ _ := hom_ext rfl

instance : MonoidalLinear k (TwLin act) where
  whiskerLeft_smul X _ _ c f := hom_ext (map_smul (act X.as) c (v f))
  smul_whiskerRight _ _ _ _ _ := hom_ext rfl

/-- The box `a ∈ A` in the empty region, as a `k`-algebra map `A → End(𝟙)`. -/
def box : A →ₐ[k] End (𝟙_ (TwLin act)) where
  toFun a := (⟨a, fun h ↦ (h rfl).elim⟩ : 𝟙_ (TwLin act) ⟶ 𝟙_ (TwLin act))
  map_one' := rfl
  map_mul' a b := hom_ext (mul_comm a b)
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := hom_ext (by
    show algebraMap k A c = v (c • 𝟙 (𝟙_ (TwLin act)))
    rw [smul_val, id_val, Algebra.algebraMap_eq_smul_one])

end TwLin

end TwLin

section Model

variable {B : Type u} {M : CoxeterMatrix B} {k A W : Type u} [CommRing k] [CommRing A]
  [Algebra k A] [Group W] (cs : CoxeterSystem M W) (act : W →* (A →ₐ[k] A))

/-- The generator `B_s`: the simple reflection `s`. -/
def gen (s : B) : TwLin act := ⟨cs.simple s⟩

/-- `B_x` is the element `x̲`. -/
theorem foldr_as (x : List B) :
    ((x.map (gen cs act)).foldr (· ⊗ ·) (𝟙_ (TwLin act))).as = cs.wordProd x := by
  induction x with
  | nil => simp [CoxeterSystem.wordProd_nil]
  | cons s x ih => simp [gen, CoxeterSystem.wordProd_cons, ih]

/-- Concatenation of words has value `1` both ways. -/
theorem wordAppendOf_v (x y : List B) :
    TwLin.v (StandardGraphs.wordAppendOf (gen cs act) x y).hom = 1 ∧
      TwLin.v (StandardGraphs.wordAppendOf (gen cs act) x y).inv = 1 := by
  induction x with
  | nil => exact ⟨rfl, rfl⟩
  | cons s x ih =>
    simp only [StandardGraphs.wordAppendOf]
    refine ⟨?_, ?_⟩
    · change act _ (TwLin.v (StandardGraphs.wordAppendOf (gen cs act) x y).hom) * 1 = 1
      rw [ih.1, map_one, mul_one]
    · change 1 * act _ (TwLin.v (StandardGraphs.wordAppendOf (gen cs act) x y).inv) = 1
      rw [ih.2, map_one, mul_one]

/-- A map in context is twisted by the word on its left. -/
theorem ctxOf_v (x w y z : List B) (g : StandardGraphs.wordOf (gen cs act) y ⟶
    StandardGraphs.wordOf (gen cs act) z) :
    TwLin.v (StandardGraphs.ctxOf (gen cs act) x w g) = act (cs.wordProd x) (TwLin.v g) := by
  have e := wordAppendOf_v cs act
  change TwLin.v (StandardGraphs.wordAppendOf (gen cs act) (x ++ y) w).hom *
      (TwLin.v (StandardGraphs.wordAppendOf (gen cs act) x y).hom *
        (act ((x.map (gen cs act)).foldr (· ⊗ ·) (𝟙_ (TwLin act))).as (TwLin.v g) *
          TwLin.v (StandardGraphs.wordAppendOf (gen cs act) x z).inv) *
      TwLin.v (StandardGraphs.wordAppendOf (gen cs act) (x ++ z) w).inv) = _
  rw [(e _ _).1, (e _ _).1, (e _ _).2, (e _ _).2, foldr_as]
  ring

end Model

local notation "R₀" => SymmetricAlgebra ℚ (Dual ℚ ℚ)

/-- The Coxeter system of `A₀`: no simple reflections. -/
abbrev cs₀ : CoxeterSystem (CoxeterMatrix.A 0) (CoxeterMatrix.A 0).Group :=
  (CoxeterMatrix.A 0).toCoxeterSystem

/-- The realization of `A₀` on `𝔥 = ℚ` (there are no roots). -/
def realA0 : (CoxeterMatrix.A 0).Realization ℚ ℚ where
  coroot s := s.elim0
  root s := s.elim0
  root_coroot s := s.elim0
  isLiftable := by
    intro s
    exact s.elim0
  twoColorQuantum_eq_zero s := s.elim0

theorem algebraMap_injective_R₀ : Function.Injective (algebraMap ℚ R₀) := fun a b hab ↦ by
  have e := congrArg (SymmetricAlgebra.lift (0 : Dual ℚ ℚ →ₗ[ℚ] ℚ)) hab
  rwa [AlgHom.commutes, AlgHom.commutes] at e

/-- `D^std`-data for `A₀` with `End(𝟙) = A` and boxes `ι : R → A`. -/
abbrev stdA0 {A : Type} [CommRing A] [Algebra ℚ A] (ι : R₀ →ₐ[ℚ] A)
    (hι : Function.Injective ι) : realA0.StandardDiagrammaticCategory cs₀ where
  C := TwLin (1 : (CoxeterMatrix.A 0).Group →* (A →ₐ[ℚ] A))
  obj := gen cs₀ 1
  cap s := s.elim0
  vertex s := s.elim0
  zigzag s := s.elim0
  vertex_symm s := s.elim0
  obj_iso X := by
    obtain ⟨x, hx⟩ := cs₀.wordProd_surjective X.as
    exact ⟨x, ⟨TwLin.isoOfEq (by rw [foldr_as, hx])⟩⟩
  smul_id_injective c c' hc := by
    have e := congrArg TwLin.v hc
    simp only [TwLin.smul_val, TwLin.id_val, ← Algebra.algebraMap_eq_smul_one] at e
    rw [← ι.commutes, ← ι.commutes] at e
    exact algebraMap_injective_R₀ (hι e)
  zamolodchikov s := s.elim0
  vertex_cyclic s := s.elim0
  box := TwLin.box.comp ι
  box_injective _ _ hab := hι (congrArg TwLin.v hab)
  slide s := s.elim0

/-- In `stdA0 ι`, a standard graph with boxes has its value in the image of `ι`. -/
theorem mem_range_of_isBoxedStandardGraph {A : Type} [CommRing A] [Algebra ℚ A]
    (ι : R₀ →ₐ[ℚ] A) (hι : Function.Injective ι) {x y : List (Fin 0)}
    {f : wordOf (stdA0 ι hι).obj x ⟶ wordOf (stdA0 ι hι).obj y}
    (hf : IsBoxedStandardGraph (stdA0 ι hι).obj (stdA0 ι hι).cap (stdA0 ι hι).vertex
      (fun r : R₀ ↦ (stdA0 ι hι).box r) f) :
    TwLin.v f ∈ Set.range ι := by
  induction hf with
  | ofStandard hg =>
    induction hg with
    | reindex h =>
      subst h
      exact ⟨1, map_one ι⟩
    | comp _ _ ih₁ ih₂ =>
      obtain ⟨a, ha⟩ := ih₁
      obtain ⟨b, hb⟩ := ih₂
      exact ⟨a * b, by rw [map_mul, ha, hb]; rfl⟩
    | capCtx _ _ s => exact s.elim0
    | cupCtx _ _ s => exact s.elim0
    | vertexCtx _ _ s => exact s.elim0
  | boxCtx x w r =>
    exact ⟨r, (ctxOf_v cs₀ 1 x w [] [] ((stdA0 ι hι).box r)).symm⟩
  | comp _ _ ih₁ ih₂ =>
    obtain ⟨a, ha⟩ := ih₁
    obtain ⟨b, hb⟩ := ih₂
    exact ⟨a * b, by rw [map_mul, ha, hb]; rfl⟩

/-- `D^std` for `A₀` over `ℚ`: `End(𝟙) = R`, generated by boxes. -/
def stdGraphA0 : realA0.StandardGraphCategory cs₀ where
  toStandardDiagrammaticCategory := stdA0 (AlgHom.id ℚ R₀) Function.injective_id
  span_boxedStandardGraph x y := by
    match x, y with
    | s :: _, _ => exact s.elim0
    | [], s :: _ => exact s.elim0
    | [], [] =>
      refine eq_top_iff.2 fun g _ ↦ Submodule.subset_span ?_
      have e : g = ctxOf (gen cs₀ 1) [] [] (y := []) (z := [])
          (TwLin.box (TwLin.v g) : wordOf (gen cs₀ 1) [] ⟶ wordOf (gen cs₀ 1) []) :=
        TwLin.hom_ext (ctxOf_v cs₀ 1 [] [] [] [] _).symm
      rw [e]
      exact .boxCtx [] [] (TwLin.v g)

end CoxeterMatrix.PrintedWitness

namespace CoxeterMatrix.Realization

open Module TensorProduct CategoryTheory MonoidalCategory StandardGraphs

variable {B : Type u} {M : CoxeterMatrix B} {k : Type u₁} {h : Type u₂} [CommRing k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h}
  {W : Type*} [Group W] {cs : CoxeterSystem M W}

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

/-- In `D^std` two `k`-linear maps out of `Hom(B_x, B_y)` that agree on the standard graphs with
boxes are equal: the hom spaces are spanned by those graphs.
Catalogue: rt-def-diagrammatic-category-d-std-standard-bimodules. -/
theorem StandardGraphCategory.linearMap_ext (D : P.StandardGraphCategory cs) (x y : List B)
    {V : Type*} [AddCommGroup V] [Module k V]
    (ℓ ℓ' : (wordOf D.obj x ⟶ wordOf D.obj y) →ₗ[k] V)
    (hℓ : ∀ f, IsBoxedStandardGraph D.obj D.cap D.vertex (fun r : 𝓡 ↦ D.box r) f → ℓ f = ℓ' f) :
    ℓ = ℓ' :=
  LinearMap.ext_on (D.span_boxedStandardGraph x y) fun _ hf ↦ hℓ _ hf

/-- If `L : D → D_Q` is the localization at `Q`, two maps of `D` with the same image under `L`
agree after a box `r ∈ R⁰` (a non-zero-divisor of `R`) in the leftmost region (they are equal
modulo `R`-torsion).
Catalogue: rt-con-d-q-localized-functor-f-q. -/
theorem LocalizedDiagrammaticCategory.IsLocalizationAtQ.exists_box_comp_eq
    {D : P.DiagrammaticHeckeModel cs} {DQ : P.LocalizedDiagrammaticCategory cs}
    {L : GeneratorFunctor D.gens DQ.gens id (AlgHom.id k 𝓡)}
    (hL : LocalizedDiagrammaticCategory.IsLocalizationAtQ L) {X Y : D.C} {φ φ' : X ⟶ Y}
    (h : L.functor.map φ = L.functor.map φ') :
    ∃ r : 𝓡, r ∈ nonZeroDivisors 𝓡 ∧
      (λ_ _).inv ≫ (D.gens.box r : 𝟙_ D.C ⟶ 𝟙_ D.C) ▷ _ ≫ (λ_ _).hom ≫ φ =
        (λ_ _).inv ≫ (D.gens.box r : 𝟙_ D.C ⟶ 𝟙_ D.C) ▷ _ ≫ (λ_ _).hom ≫ φ' := by
  obtain ⟨r, hr, h0⟩ := hL.2 X Y (φ - φ') (by rw [Functor.map_sub, h, sub_self])
  simp only [Preadditive.comp_sub, sub_eq_zero] at h0
  exact ⟨r, hr, h0⟩

end CoxeterMatrix.Realization

namespace CoxeterMatrix.Realization

open Module CategoryTheory MonoidalCategory StandardGraphs PrintedWitness

/-- The auxiliary `StandardDiagrammaticCategory` admits models whose maps are not spanned by
standard graphs with boxes: for `A₀` over `ℚ`, `End(𝟙) = R × R` with the boxes `f ↦ (f, f)`
(the map `(1, 0)` is not a combination); so `StandardGraphCategory` is strictly stronger.
Catalogue: rt-def-diagrammatic-category-d-std-standard-bimodules. -/
theorem StandardGraphCategory.exists_span_boxedStandardGraph_ne_top :
    ∃ (P : (CoxeterMatrix.A 0).Realization ℚ ℚ)
      (D : P.StandardDiagrammaticCategory.{0, 0, 0, 0, 0} (CoxeterMatrix.A 0).toCoxeterSystem),
      Submodule.span ℚ {f : wordOf D.obj [] ⟶ wordOf D.obj [] |
        IsBoxedStandardGraph D.obj D.cap D.vertex
          (fun r : SymmetricAlgebra ℚ (Dual ℚ ℚ) ↦ D.box r) f} ≠ ⊤ := by
  let ι : SymmetricAlgebra ℚ (Dual ℚ ℚ) →ₐ[ℚ]
      SymmetricAlgebra ℚ (Dual ℚ ℚ) × SymmetricAlgebra ℚ (Dual ℚ ℚ) :=
    (AlgHom.id ℚ _).prod (AlgHom.id ℚ _)
  have hι : Function.Injective ι := fun a b hab ↦ congrArg Prod.fst hab
  refine ⟨realA0, stdA0 ι hι, fun htop ↦ ?_⟩
  let S : Submodule ℚ (wordOf (stdA0 ι hι).obj [] ⟶ wordOf (stdA0 ι hι).obj []) :=
    { carrier := {g | (TwLin.v g).1 = (TwLin.v g).2}
      add_mem' := fun {a b} ha hb ↦ by
        have ha' : (TwLin.v a).1 = (TwLin.v a).2 := ha
        have hb' : (TwLin.v b).1 = (TwLin.v b).2 := hb
        show (TwLin.v a + TwLin.v b).1 = (TwLin.v a + TwLin.v b).2
        rw [Prod.fst_add, Prod.snd_add, ha', hb']
      zero_mem' := rfl
      smul_mem' := fun c a ha ↦ by
        have ha' : (TwLin.v a).1 = (TwLin.v a).2 := ha
        show (c • TwLin.v a).1 = (c • TwLin.v a).2
        rw [Prod.smul_fst, Prod.smul_snd, ha'] }
  have hle : Submodule.span ℚ {f : wordOf (stdA0 ι hι).obj [] ⟶ wordOf (stdA0 ι hι).obj [] |
      IsBoxedStandardGraph (stdA0 ι hι).obj (stdA0 ι hι).cap (stdA0 ι hι).vertex
        (fun r : SymmetricAlgebra ℚ (Dual ℚ ℚ) ↦ (stdA0 ι hι).box r) f} ≤ S :=
    Submodule.span_le.2 fun f hf ↦ by
      obtain ⟨a, ha⟩ := mem_range_of_isBoxedStandardGraph ι hι hf
      show (TwLin.v f).1 = (TwLin.v f).2
      rw [← ha]
      rfl
  rw [htop] at hle
  have h10 : ((1 : SymmetricAlgebra ℚ (Dual ℚ ℚ)), (0 : SymmetricAlgebra ℚ (Dual ℚ ℚ))).1 =
      ((1 : SymmetricAlgebra ℚ (Dual ℚ ℚ)), (0 : SymmetricAlgebra ℚ (Dual ℚ ℚ))).2 :=
    hle (Submodule.mem_top (x := (TwLin.box ((1 : SymmetricAlgebra ℚ (Dual ℚ ℚ)),
      (0 : SymmetricAlgebra ℚ (Dual ℚ ℚ))) : wordOf (stdA0 ι hι).obj [] ⟶
        wordOf (stdA0 ι hι).obj [])))
  exact one_ne_zero (algebraMap_injective_R₀ (by rw [map_one, map_zero]; exact h10))

/-- A sound object satisfies `StandardGraphCategory`: for `A₀` over `ℚ`, `End(𝟙) = R` with the
identity boxes, every map is a box, and the boxes are injective (`R` is not zero).
Catalogue: rt-def-diagrammatic-category-d-std-standard-bimodules. -/
theorem StandardGraphCategory.exists_box_injective :
    ∃ (P : (CoxeterMatrix.A 0).Realization ℚ ℚ)
      (D : P.StandardGraphCategory.{0, 0, 0, 0, 0} (CoxeterMatrix.A 0).toCoxeterSystem),
      D.box (1 : SymmetricAlgebra ℚ (Dual ℚ ℚ)) ≠ D.box 0 :=
  ⟨realA0, stdGraphA0, fun h ↦ one_ne_zero (algebraMap_injective_R₀
    (by rw [map_one, map_zero]; exact stdGraphA0.box_injective h))⟩

end CoxeterMatrix.Realization

end

