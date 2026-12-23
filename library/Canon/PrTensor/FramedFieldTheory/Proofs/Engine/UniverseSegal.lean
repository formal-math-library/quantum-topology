/-
Completeness along bijective families of maps of two universes.
-/
import Canon.HigherCat.GammaComplete
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.UniverseDuals
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.WeakEquivalence

/-!
# Completeness along bijective families of maps of two universes

Being a Kan complex, a weak equivalence of Kan complexes, a homotopy pullback square or a
complete Segal space is carried along bijective families of maps of simplicial sets of two
universes, hence so is being a symmetric monoidal complete n-fold Segal space.

## Main results

* `BraidedDualizability.FFTEngine.kanComplex_of_bijective`
* `BraidedDualizability.FFTEngine.isWeakEquivalence_of_bijective`
* `BraidedDualizability.FFTEngine.isSymmetricMonoidalComplete_of_families`
-/

universe a b

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits HigherCat
open BraidedDualizability.BrTensModel.Small

namespace BraidedDualizability.FFTEngine

/-- The boundaries of the standard simplices of two universes. -/
def boundaryFamily (m : ℕ) : UHom (∂Δ[m] : SSet.{a}) (∂Δ[m] : SSet.{b}) where
  app j x := ⟨(UHom.simplex ⦋m⦌).app j x.1, x.2⟩
  naturality _ _ := rfl

theorem bijective_boundaryFamily (m : ℕ) (j : SimplexCategoryᵒᵖ) :
    Function.Bijective ((boundaryFamily.{a, b} m).app j) :=
  Function.bijective_iff_has_inverse.2 ⟨(boundaryFamily.{b, a} m).app j, fun _ => rfl, fun _ => rfl⟩

/-- The horns of the standard simplices of two universes. -/
def hornFamily (m : ℕ) (i : Fin (m + 1)) : UHom (Λ[m, i] : SSet.{a}) (Λ[m, i] : SSet.{b}) where
  app j x := ⟨(UHom.simplex ⦋m⦌).app j x.1, x.2⟩
  naturality _ _ := rfl

theorem bijective_hornFamily (m : ℕ) (i : Fin (m + 1)) (j : SimplexCategoryᵒᵖ) :
    Function.Bijective ((hornFamily.{a, b} m i).app j) :=
  Function.bijective_iff_has_inverse.2 ⟨(hornFamily.{b, a} m i).app j, fun _ => rfl, fun _ => rfl⟩

section Space

variable {X X' : SSet.{a}} {Y Y' : SSet.{b}}

/-- A simplicial set in bijection with a Kan complex is a Kan complex. -/
theorem kanComplex_of_bijective (S : UHom X Y) (hS : ∀ m, Function.Bijective (S.app m))
    [SSet.KanComplex X] : SSet.KanComplex Y := by
  rw [SSet.KanComplex.iff]
  intro m i g hg
  obtain ⟨ψ, hψ⟩ := (UHom.bijective_conj (hornFamily.{b, a} (m + 1) i) S
    (bijective_hornFamily _ _) hS).2 hg.desc
  obtain ⟨φ, hφ⟩ := SSet.KanComplex.hornFilling ψ
  refine ⟨(UHom.simplex.{b, a} ⦋m + 1⦌).conj S φ, fun j hj => ?_⟩
  have e : (Λ[m + 1, i] : (Δ[m + 1] : SSet.{b}).Subcomplex).ι ≫
      (UHom.simplex.{b, a} ⦋m + 1⦌).conj S φ = hg.desc := by
    rw [UHom.comp_conj (F := hornFamily.{b, a} (m + 1) i)
      (l := (Λ[m + 1, i] : (Δ[m + 1] : SSet.{a}).Subcomplex).ι) (fun _ _ => rfl), ← hφ, hψ]
  rw [← SSet.horn.ι_ι i j hj, Category.assoc, e]
  exact SSet.horn.IsCompatible.ι_desc _ _ _

/-- A map in bijection with a weak equivalence of Kan complexes is a weak equivalence. -/
theorem isWeakEquivalence_of_bijective {S : UHom X Y} {T : UHom X' Y'}
    (hS : ∀ m, Function.Bijective (S.app m)) (hT : ∀ m, Function.Bijective (T.app m))
    {f : X ⟶ X'} {g : Y ⟶ Y'} (h : S.Commutes T f g) [SSet.KanComplex X] [SSet.KanComplex X']
    (hf : IsWeakEquivalence f) : IsWeakEquivalence g := by
  have := kanComplex_of_bijective S hS
  have := kanComplex_of_bijective T hT
  rw [isWeakEquivalence_iff_boundary] at hf ⊢
  intro m s t w
  have h₁ : T.Commutes T (𝟙 X') (𝟙 Y') := UHom.Commutes.id T
  let P : UHom (hoPullback f (𝟙 X')) (hoPullback g (𝟙 Y')) := UHom.fibreProduct h h₁
  have hP : ∀ j, Function.Bijective (P.app j) := UHom.bijective_fibreProduct h h₁ hS hT hT
  let E : UHom (∂Δ[m] : SSet.{b}) (∂Δ[m] : SSet.{a}) := boundaryFamily m
  let F := UHom.simplex.{b, a} ⦋m⦌
  obtain ⟨s₀, hs₀⟩ := (UHom.bijective_conj E P (bijective_boundaryFamily m) hP).2 s
  obtain ⟨t₀, ht₀⟩ := (UHom.bijective_conj F T (UHom.bijective_simplex _) hT).2 t
  have hι : ∀ {Z : SSet.{a}} {W : SSet.{b}} (U : UHom Z W) (φ : Δ[m] ⟶ Z),
      (∂Δ[m] : (Δ[m] : SSet.{b}).Subcomplex).ι ≫ F.conj U φ =
        E.conj U ((∂Δ[m] : (Δ[m] : SSet.{a}).Subcomplex).ι ≫ φ) :=
    fun U φ => UHom.comp_conj (F := E) (fun _ _ => rfl) U φ
  have w₀ : s₀ ≫ hoPullback.snd f (𝟙 X') =
      (∂Δ[m] : (Δ[m] : SSet.{a}).Subcomplex).ι ≫ t₀ := by
    apply (UHom.bijective_conj E T (bijective_boundaryFamily m) hT).1
    rw [← UHom.conj_comp E (UHom.commutes_snd h h₁), hs₀, w, ← ht₀, hι]
  obtain ⟨l, hl, hl'⟩ := hf m s₀ t₀ w₀
  refine ⟨F.conj P l, ?_, ?_⟩
  · rw [hι, hl, hs₀]
  · rw [UHom.conj_comp F (UHom.commutes_snd h h₁), hl', ht₀]

/-- A square in bijection with a homotopy pullback square of Kan complexes is one. -/
theorem isHomotopyPullback_of_bijective {W₁ X₁ Y₁ Z₁ : SSet.{a}} {W₂ X₂ Y₂ Z₂ : SSet.{b}}
    {Sw : UHom W₁ W₂} {Sx : UHom X₁ X₂} {Sy : UHom Y₁ Y₂} {Sz : UHom Z₁ Z₂}
    (hw : ∀ m, Function.Bijective (Sw.app m)) (hx : ∀ m, Function.Bijective (Sx.app m))
    (hy : ∀ m, Function.Bijective (Sy.app m)) (hz : ∀ m, Function.Bijective (Sz.app m))
    {p₁ : W₁ ⟶ X₁} {q₁ : W₁ ⟶ Y₁} {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁} {p₂ : W₂ ⟶ X₂}
    {q₂ : W₂ ⟶ Y₂} {f₂ : X₂ ⟶ Z₂} {g₂ : Y₂ ⟶ Z₂} (hp : Sw.Commutes Sx p₁ p₂)
    (hq : Sw.Commutes Sy q₁ q₂) (hf : Sx.Commutes Sz f₁ f₂) (hg : Sy.Commutes Sz g₁ g₂)
    [SSet.KanComplex W₁] [SSet.KanComplex X₁] [SSet.KanComplex Y₁] [SSet.KanComplex Z₁]
    (h : IsHomotopyPullback p₁ q₁ f₁ g₁) : IsHomotopyPullback p₂ q₂ f₂ g₂ := by
  have := kanComplex_of_bijective Sx hx
  have := kanComplex_of_bijective Sy hy
  have := kanComplex_of_bijective Sz hz
  have w₂ : p₂ ≫ f₂ = q₂ ≫ g₂ := by
    ext m y
    obtain ⟨x, rfl⟩ := (hw m).2 y
    exact ((hp.comp hf) m x).symm.trans
      ((congrArg (fun φ : W₁ ⟶ Z₁ => Sz.app m (φ.app m x)) h.1).trans ((hq.comp hg) m x))
  have : SSet.KanComplex (hoPullback f₁ g₁) := kanComplex_hoPullback f₁ g₁
  exact (isHomotopyPullback_iff w₂).2 (isWeakEquivalence_of_bijective hw
    (UHom.bijective_fibreProduct hf hg hx hy hz) (UHom.commutes_lift h.1 w₂ hf hg hp hq)
    ((isHomotopyPullback_iff h.1).1 h))

/-- The family on a product. -/
noncomputable def piFamily {ι : Type} {F : ι → SSet.{a}} {G : ι → SSet.{b}}
    (S : ∀ i, UHom (F i) (G i)) : UHom (∏ᶜ F) (∏ᶜ G) where
  app m x := SSet.yonedaEquiv (Limits.Pi.lift fun i =>
    (UHom.simplex m.unop).conj (S i) (SSet.yonedaEquiv.symm x ≫ Limits.Pi.π F i))
  naturality {m m'} g x := by
    obtain ⟨m⟩ := m
    obtain ⟨m'⟩ := m'
    obtain ⟨g, rfl⟩ : ∃ g' : m' ⟶ m, g'.op = g := ⟨g.unop, rfl⟩
    rw [← SSet.yonedaEquiv_symm_naturality_left, SSet.yonedaEquiv_naturality]
    refine congrArg SSet.yonedaEquiv (Pi.hom_ext _ _ fun i => ?_)
    simp only [Category.assoc, Limits.Pi.lift_π]
    exact (UHom.comp_conj (UHom.commutes_simplex g) _ _).symm

theorem bijective_piFamily {ι : Type} {F : ι → SSet.{a}} {G : ι → SSet.{b}}
    (S : ∀ i, UHom (F i) (G i)) (hS : ∀ i m, Function.Bijective ((S i).app m))
    (m : SimplexCategoryᵒᵖ) : Function.Bijective ((piFamily S).app m) := by
  refine ⟨fun x y e => ?_, fun z => ?_⟩
  · apply SSet.yonedaEquiv.symm.injective
    refine Pi.hom_ext _ _ fun i => (UHom.bijective_conj (UHom.simplex m.unop) (S i)
      (UHom.bijective_simplex _) (hS i)).1 ?_
    have e' := congrArg (· ≫ Limits.Pi.π G i) (SSet.yonedaEquiv.injective e)
    simpa only [Limits.Pi.lift_π] using e'
  · choose y hy using fun i => (UHom.bijective_conj (UHom.simplex m.unop) (S i)
      (UHom.bijective_simplex _) (hS i)).2 (SSet.yonedaEquiv.symm z ≫ Limits.Pi.π G i)
    refine ⟨SSet.yonedaEquiv (Limits.Pi.lift y), ?_⟩
    refine (congrArg SSet.yonedaEquiv (Pi.hom_ext _ _ fun i => ?_)).trans
      (SSet.yonedaEquiv.apply_symm_apply z)
    rw [Limits.Pi.lift_π, Equiv.symm_apply_apply, Limits.Pi.lift_π, hy]

/-- Families commute with maps into products when they do with all components. -/
theorem commutes_piFamily {ι : Type} {F : ι → SSet.{a}} {G : ι → SSet.{b}}
    {S : UHom X Y} {T : ∀ i, UHom (F i) (G i)} {f : ∀ i, X ⟶ F i} {g : ∀ i, Y ⟶ G i}
    (h : ∀ i, S.Commutes (T i) (f i) (g i)) :
    S.Commutes (piFamily T) (Limits.Pi.lift f) (Limits.Pi.lift g) := by
  intro m x
  obtain ⟨m⟩ := m
  obtain ⟨φ, rfl⟩ := SSet.yonedaEquiv.surjective x
  rw [← UHom.yonedaEquiv_conj S, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
  refine congrArg SSet.yonedaEquiv (Pi.hom_ext _ _ fun i => ?_)
  rw [Limits.Pi.lift_π, Category.assoc, Limits.Pi.lift_π, Equiv.symm_apply_apply, Category.assoc,
    Limits.Pi.lift_π, UHom.conj_comp _ (h i)]

end Space

section Segal

variable {X : SimplicialObject SSet.{a}} {Y : SimplicialObject SSet.{b}} (T : UTrans X Y)
  (hT : T.IsBijective)

/-- A family carries arrows given by points of the space of arrows to those of the images. -/
theorem hoMap_ofEdge (e : (X _⦋1⦌) _⦋0⦌) :
    hoMap T (HoArrow.ofEdge e) = HoArrow.ofEdge ((T.app (op ⦋1⦌)).app (op ⦋0⦌) e) := by
  rw [HoArrow.ofEdge, hoMap_eq T (T.natural _ _ e) (T.natural _ _ e)]
  refine congrArg (fun q => (⟨_, _, SSet.π₀.mk q⟩ : HoArrow Y)) ?_
  exact UHom.app_yonedaEquiv (UHom.commutes_lift _ _ _ _ (commutes_constPoint _ _)
    (UHom.Commutes.id _))

/-- A family carries invertible arrows to invertible arrows. -/
theorem isInvertible_app {e : (X _⦋1⦌) _⦋0⦌} (h : IsInvertible X e) :
    IsInvertible Y ((T.app (op ⦋1⦌)).app (op ⦋0⦌) e) := by
  rw [← HoArrow.isIso_ofEdge_iff, ← hoMap_ofEdge]
  exact isIso_hoMap T ((HoArrow.isIso_ofEdge_iff e).2 h)

include hT in
theorem isInvertible_app_iff (e : (X _⦋1⦌) _⦋0⦌) :
    IsInvertible Y ((T.app (op ⦋1⦌)).app (op ⦋0⦌) e) ↔ IsInvertible X e := by
  refine ⟨fun h => ?_, isInvertible_app T⟩
  have e₀ : ((T.inv hT).app (op ⦋1⦌)).app (op ⦋0⦌) ((T.app (op ⦋1⦌)).app (op ⦋0⦌) e) = e :=
    (hT _ _).1 ((T.app _).app_inv (hT _) _ _)
  exact e₀ ▸ isInvertible_app (T.inv hT) h

include hT in
/-- The family on the spaces of invertible arrows. -/
noncomputable def invFamily : UHom (invSpace X : SSet.{a}) (invSpace Y : SSet.{b}) where
  app m s := ⟨(T.app (op ⦋1⦌)).app m s.1, fun i => by
    rw [← UHom.naturality, isInvertible_app_iff T hT]
    exact s.2 i⟩
  naturality g s := Subtype.ext ((T.app (op ⦋1⦌)).naturality g s.1)

theorem bijective_invFamily (m : SimplexCategoryᵒᵖ) :
    Function.Bijective ((invFamily T hT).app m) := by
  refine ⟨fun s t e => Subtype.ext ((hT _ m).1 (congrArg Subtype.val e)), fun t => ?_⟩
  obtain ⟨x, hx⟩ := (hT (op ⦋1⦌) m).2 t.1
  refine ⟨⟨x, fun i => (isInvertible_app_iff T hT _).1 ?_⟩, Subtype.ext hx⟩
  rw [UHom.naturality, hx]
  exact t.2 i

include hT in
/-- A simplicial space in bijection with a Segal space is one. -/
theorem isSegalSpace_of_bijective (h : IsSegalSpace X) : IsSegalSpace Y := by
  have hk : ∀ j, SSet.KanComplex (X.obj j) := fun ⟨⟨j⟩⟩ => h.1 j
  refine ⟨fun j => kanComplex_of_bijective (T.app _) (hT _), fun p q => ?_⟩
  exact isHomotopyPullback_of_bijective (hT _) (hT _) (hT _) (hT _) (T.natural _) (T.natural _)
    (T.natural _) (T.natural _) (h.2 p q)

include hT in
/-- A simplicial space in bijection with a complete Segal space is one. -/
theorem isCompleteSegalSpace_of_bijective (h : IsCompleteSegalSpace X) :
    IsCompleteSegalSpace Y := by
  have : SSet.KanComplex (X _⦋0⦌) := h.1.1 0
  have : SSet.KanComplex (invSpace X : SSet.{a}) := kanComplex_invSpace h.1.1
  exact ⟨isSegalSpace_of_bijective T hT h.1, isWeakEquivalence_of_bijective (f := toInvSpace X) (hT _)
    (bijective_invFamily T hT) (fun m x => Subtype.ext (T.natural (SimplexCategory.σ 0).op m x)) h.2⟩

end Segal

section NUple

variable {n : ℕ} {X : NUpleSimplicialSpace.{a} n} {Y : NUpleSimplicialSpace.{b} n}
  (T : UTrans X Y) (hT : T.IsBijective)

/-- The family on a slice. -/
def sliceFamily (i : Fin n) (K : Fin n → SimplexCategory) :
    UTrans (X.slice i K) (Y.slice i K) where
  app _ := T.app _
  natural _ := T.natural _

include hT in
/-- An n-uple simplicial space in bijection with an n-fold Segal space with Kan levels is one. -/
theorem isNFoldSegal_of_bijective [∀ K, SSet.KanComplex (X.obj K)] (h : IsNFoldSegal X) :
    IsNFoldSegal Y :=
  ⟨fun i K => isSegalSpace_of_bijective (sliceFamily T i K) (fun _ => hT _) (h.1 i K),
    fun i K L => isWeakEquivalence_of_bijective (hT _) (hT _) (T.natural _) (h.2 i K L)⟩

include hT in
/-- An n-uple simplicial space in bijection with a complete n-fold Segal space is one. -/
theorem isCompleteNFoldSegal_of_bijective (h : IsCompleteNFoldSegal X) :
    IsCompleteNFoldSegal Y := by
  have hK : ∀ K, SSet.KanComplex (X.obj K) := fun K => h.2.1 K.unop
  exact ⟨isNFoldSegal_of_bijective T hT h.1,
    fun K => kanComplex_of_bijective (T.app _) (hT _),
    fun i K => isCompleteSegalSpace_of_bijective (sliceFamily T i _) (fun _ => hT _) (h.2.2 i K)⟩

end NUple

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{a} n}
  {A' : SegalGamma ⥤ NUpleSimplicialSpace.{b} n} (U : ∀ m, UTrans (A.obj m) (A'.obj m))
  (hU : ∀ {m m' : SegalGamma} (φ : m ⟶ m'), (U m).Commutes (U m') (A.map φ) (A'.map φ))
  (hb : ∀ m, (U m).IsBijective)

include hU hb in
/-- A Γ-object in bijection with a symmetric monoidal n-fold Segal space with Kan levels is
one. -/
theorem isSymmetricMonoidal_of_families (hK : ∀ m K, SSet.KanComplex ((A.obj m).obj K))
    (h : IsSymmetricMonoidal A) : IsSymmetricMonoidal A' := by
  refine ⟨fun m => @isNFoldSegal_of_bijective _ _ _ (U m) (hb m) (hK m) (h.1 m), fun m K => ?_⟩
  have := hK (m : ℕ) K
  have : SSet.KanComplex (∏ᶜ fun _ : Fin m => (A.obj (1 : ℕ)).obj K) :=
    @kanComplex_pi _ (fun _ : Fin m => (A.obj (1 : ℕ)).obj K) fun _ => hK _ K
  exact isWeakEquivalence_of_bijective (hb (m : ℕ) K)
    (bijective_piFamily (fun _ => (U (1 : ℕ)).app K) fun _ => hb _ K)
    (commutes_piFamily fun β => hU (SegalGamma.segalMorphism m β) K) (h.2 m K)

include hU hb in
/-- A Γ-object in bijection with a symmetric monoidal complete n-fold Segal space is one. -/
theorem isSymmetricMonoidalComplete_of_families (h : IsSymmetricMonoidalComplete A) :
    IsSymmetricMonoidalComplete A' :=
  ⟨isSymmetricMonoidal_of_families U hU hb (fun m K => (h.2 m).2.1 K.unop) h.1,
    fun m => isCompleteNFoldSegal_of_bijective (U m) (hb m) (h.2 m)⟩

end BraidedDualizability.FFTEngine
