import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Injective
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.BaseChange
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.EdgeComparison
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Restriction
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.StringGlueSpace

/-!
# Gluing of strings in a fibrant replacement

Let an injectively fibrant diagram receive a levelwise weak equivalence from the spaces of strings.
Over one point its restrictions from `[a + 1]` to `[a]` and `[1]` over the common vertex give,
along the direction of lengths of strings, a map surjective on objects and trivial relative to the
ends on edges.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

attribute [local simp] pullback.lift_fst pullback.lift_snd

namespace BraidedDualizability.BrTensModel.Universe

open Canon

/-- A Kan fibration surjective on components is surjective on vertices. -/
theorem surjective_app_of_surjective_mapπ₀ {E B : SSet.{w}} [SSet.KanComplex B] (p : E ⟶ B)
    [Fibration p] (h : Function.Surjective (SSet.mapπ₀ p)) :
    Function.Surjective (p.app (op ⦋0⦌)) := by
  intro b
  obtain ⟨x, hx⟩ := h (SSet.π₀.mk b)
  induction x with
  | mk x =>
    rw [SSet.mapπ₀_mk] at hx
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq hx
    obtain ⟨y, -, hy⟩ := exists_lift_edge p x 1 e.edge e.src_eq
    refine ⟨E.δ 0 y, ?_⟩
    rw [SimplicialObject.δ, NatTrans.naturality_apply, hy]
    exact e.tgt_eq

/-- A product over two indices is a binary product. -/
theorem isIso_piPair (K : SSet.{w}) :
    IsIso (lift (Pi.π (fun _ : Fin 2 ↦ K) 0) (Pi.π (fun _ : Fin 2 ↦ K) 1)) :=
  ⟨Pi.lift (Fin.cases (fst K K) fun _ ↦ snd K K), Pi.hom_ext _ _ fun i ↦ by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simp
      · rw [Category.assoc, Pi.lift_π, Category.id_comp]
        exact CartesianMonoidalCategory.lift_snd _ _,
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp; rfl)⟩

namespace TensorMoritaDiagram

open MultiSimplicialSpace

/-- The index of the spaces of strings on `[a]` over `m` points, with chains of a given length. -/
abbrev cellIndex (m a : ℕ) (c : SimplexCategory) : SegalGamma × (MultiSimplex 3)ᵒᵖ :=
  (SegalGamma.mk m, op ![⦋a⦌, ⦋0⦌, c])

/-- A map of the first simplicial index alone. -/
def firstIndexMap {a a' : ℕ} (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) (c : SimplexCategory) :
    (![⦋a'⦌, ⦋0⦌, c] : MultiSimplex 3) ⟶ ![⦋a⦌, ⦋0⦌, c] :=
  Fin.cases f (Fin.cases (𝟙 _) (Fin.cases (𝟙 _) fun i ↦ i.elim0))

/-- The map of indices given by a map of finite pointed sets and one of the first simplicial
index. -/
abbrev indexMap {m m' a a' : ℕ} (g : SegalGamma.mk m ⟶ SegalGamma.mk m')
    (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) (c : SimplexCategory) :
    cellIndex m a c ⟶ cellIndex m' a' c :=
  (g, (firstIndexMap f c).op)

variable (P : TensorMoritaDiagram.{w}) {m m' a a' : ℕ} (c : SimplexCategory)

/-- Restriction of spaces of strings along a map of indices. -/
theorem stringSpace_directionFamily_map (g : SegalGamma.mk m ⟶ SegalGamma.mk m')
    (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) (b : ℕ) :
    ((P.stringSpace.directionFamily 1).map (indexMap g f c)).app (op ⦋b⦌) =
      coreNerve.{w}.map (X := (P.cat m a b, op c)) (Y := (P.cat m' a' b, op c))
        (P.map (X := (SegalGamma.mk m, op ⦋a⦌, op ⦋b⦌)) (Y := (SegalGamma.mk m', op ⦋a'⦌, op ⦋b⦌))
          (g, f.op, 𝟙 _), 𝟙 (op c)) := by
  rw [GammaSpace.directionFamily_map_app]
  let v : (directionFunctor 1 (![⦋a'⦌, ⦋0⦌, c] : MultiSimplex 3)).obj ⦋b⦌ ⟶
      (directionFunctor 1 (![⦋a⦌, ⦋0⦌, c] : MultiSimplex 3)).obj ⦋b⦌ :=
    Fin.cases f (Fin.cases (𝟙 ⦋b⦌) (Fin.cases (𝟙 c) fun i ↦ i.elim0))
  have e : ((directionFunctors 1).map (firstIndexMap f c)).app ⦋b⦌ = v := funext fun j ↦ by
    fin_cases j
    · exact (Category.id_comp (obj := SimplexCategory) _).trans
        (Category.comp_id (obj := SimplexCategory) f)
    · rfl
    · exact (Category.id_comp (obj := SimplexCategory) _).trans
        (Category.comp_id (obj := SimplexCategory) (𝟙 c))
  change P.stringSpace.map (X := (SegalGamma.mk m, _)) (Y := (SegalGamma.mk m', _))
    (g, (((directionFunctors 1).map (firstIndexMap f c)).app ⦋b⦌).op) = _
  rw [e]
  rfl

/-- A map of indices is injective on elements when both of its parts are cancellable. -/
theorem injective_restrictIndex_indexMap (g : SegalGamma.mk m ⟶ SegalGamma.mk m') [Epi g]
    (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) [Mono f] (x : SegalGamma × (MultiSimplex 3)ᵒᵖ) :
    Function.Injective (GammaSpace.restrictIndex (i := 1) (x := x) (indexMap g f c)) := by
  rintro ⟨e, u⟩ ⟨e', u'⟩ h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  refine Prod.ext ((cancel_epi g).1 h₁) (funext fun l ↦ ?_)
  have hl := congrFun h₂ l
  obtain ⟨l, hl'⟩ := l
  fin_cases l
  · exact (cancel_mono f).1 hl
  · exact absurd rfl hl'
  · exact (cancel_mono (𝟙 c)).1 hl

variable {X : GammaSpace.{w} 3} (η : P.stringSpace ⟶ X)

/-- The comparison at the spaces of strings of a given length. -/
abbrev columnUnit (m a b : ℕ) : coreNerve.{w}.obj (P.cat m a b, op c) ⟶
    ((X.directionFamily 1).obj (cellIndex m a c)).obj (op ⦋b⦌) :=
  η.app (SegalGamma.mk m, op ((directionFunctor 1 (![⦋a⦌, ⦋0⦌, c] : MultiSimplex 3)).obj ⦋b⦌))

theorem columnUnit_natural (g : SegalGamma.mk m ⟶ SegalGamma.mk m')
    (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) (b : ℕ) :
    coreNerve.{w}.map (X := (P.cat m a b, op c)) (Y := (P.cat m' a' b, op c))
        (P.map (X := (SegalGamma.mk m, op ⦋a⦌, op ⦋b⦌)) (Y := (SegalGamma.mk m', op ⦋a'⦌, op ⦋b⦌))
          (g, f.op, 𝟙 _), 𝟙 (op c)) ≫ P.columnUnit c η m' a' b =
      P.columnUnit c η m a b ≫ ((X.directionFamily 1).map (indexMap g f c)).app (op ⦋b⦌) := by
  rw [← stringSpace_directionFamily_map, GammaSpace.directionFamily_map_app,
    GammaSpace.directionFamily_map_app]
  exact η.naturality _

theorem columnUnit_endMap (i : Fin 2) :
    P.endMap (op c) m a i ≫ P.columnUnit c η m a 0 = P.columnUnit c η m a 1 ≫
      ((X.directionFamily 1).obj (cellIndex m a c)).map (SimplexCategory.δ i).op :=
  η.naturality
    (X := (SegalGamma.mk m, op ((directionFunctor 1 (![⦋a⦌, ⦋0⦌, c] : MultiSimplex 3)).obj ⦋1⦌)))
    (Y := (SegalGamma.mk m, op ((directionFunctor 1 (![⦋a⦌, ⦋0⦌, c] : MultiSimplex 3)).obj ⦋0⦌)))
    (𝟙 _, ((directionFunctor 1 (![⦋a⦌, ⦋0⦌, c] : MultiSimplex 3)).map (SimplexCategory.δ i)).op)

/-- The levels along the direction of lengths of strings are Kan complexes. -/
theorem kanComplex_cell {X : GammaSpace.{w} 3} (hX : IsInjectivelyFibrant X) (m a : ℕ)
    (c : SimplexCategory) (b : ℕ) :
    SSet.KanComplex (((X.directionFamily 1).obj (cellIndex m a c)).obj (op ⦋b⦌)) :=
  hX.kanComplex_obj (SegalGamma.mk m,
    op ((directionFunctor 1 (![⦋a⦌, ⦋0⦌, c] : MultiSimplex 3)).obj ⦋b⦌))

/-- The front. -/
abbrev frontIndex (a : ℕ) (c : SimplexCategory) : cellIndex 1 (a + 1) c ⟶ cellIndex 1 a c :=
  indexMap (𝟙 _) (SimplicialSpace.frontIncl a 1) c

/-- The last edge. -/
abbrev backIndex (a : ℕ) (c : SimplexCategory) : cellIndex 1 (a + 1) c ⟶ cellIndex 1 1 c :=
  indexMap (𝟙 _) (SimplicialSpace.backIncl a 1) c

/-- The last vertex. -/
abbrev lastIndex (a : ℕ) (c : SimplexCategory) : cellIndex 1 a c ⟶ cellIndex 1 0 c :=
  indexMap (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)) c

/-- The first vertex. -/
abbrev firstIndex (c : SimplexCategory) : cellIndex 1 1 c ⟶ cellIndex 1 0 c :=
  indexMap (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) c

theorem frontIndex_lastIndex (a : ℕ) :
    frontIndex a c ≫ lastIndex a c = backIndex a c ≫ firstIndex c := by
  refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun l ↦ ?_))
  fin_cases l
  · exact SimplicialSpace.frontIncl_comp_last a 1
  · rfl
  · rfl

/-- The front and the last edge cut out the index of their gluing. -/
theorem cutsOut_glue (a : ℕ) :
    GammaSpace.CutsOut 1 (frontIndex a c) (backIndex a c) (lastIndex a c) (firstIndex c) := by
  have hf : Mono (SimplicialSpace.frontIncl a 1) :=
    SimplexCategory.mono_iff_injective.2 fun i j h ↦
      Fin.ext (congrArg Fin.val h :)
  have hb : Mono (SimplicialSpace.backIncl a 1) :=
    SimplexCategory.mono_iff_injective.2 fun i j h ↦
      Fin.ext (Nat.add_left_cancel (congrArg Fin.val h :))
  refine ⟨injective_restrictIndex_indexMap c _ _, injective_restrictIndex_indexMap c _ _, ?_⟩
  rintro x ⟨e₁, u₁⟩ ⟨e₂, u₂⟩ h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  obtain rfl : e₁ = e₂ := by simpa using h₁
  have h0 := congrFun h₂ ⟨0, by decide⟩
  have key : ∀ j, ((u₁ ⟨0, by decide⟩).toOrderHom j : ℕ) = a ∧
      ((u₂ ⟨0, by decide⟩).toOrderHom j : ℕ) = 0 := fun j ↦ by
    have e : ((u₁ ⟨0, by decide⟩).toOrderHom j : ℕ) = a + ((u₂ ⟨0, by decide⟩).toOrderHom j : ℕ) :=
      congrArg (fun φ ↦ ((SimplexCategory.Hom.toOrderHom φ) j : ℕ)) h0
    have : ((u₁ ⟨0, by decide⟩).toOrderHom j : ℕ) < a + 1 :=
      ((u₁ ⟨0, by decide⟩).toOrderHom j).isLt
    omega
  have h2 : u₁ ⟨2, by decide⟩ = u₂ ⟨2, by decide⟩ := by
    have := congrFun h₂ ⟨2, by decide⟩
    exact (cancel_mono (𝟙 c)).1 this
  let u₀ : OtherCoordinates 1 (![⦋0⦌, ⦋0⦌, c] : MultiSimplex 3) x.2.unop := fun l ↦
    if h : l.1 = 2 then eqToHom (congrArg x.2.unop h) ≫ u₁ ⟨2, by decide⟩ ≫
      eqToHom (congrArg (![⦋0⦌, ⦋0⦌, c] : MultiSimplex 3) h).symm
    else SimplexCategory.const _ _ 0
  refine ⟨(e₁, u₀), Prod.ext (Category.id_comp _) (funext fun l ↦ ?_),
    Prod.ext (Category.id_comp _) (funext fun l ↦ ?_)⟩ <;>
    (obtain ⟨l, hl⟩ := l; fin_cases l)
  · ext j : 3
    exact Fin.ext (key j).1.symm
  · exact absurd rfl hl
  · exact ((congrArg (· ≫ 𝟙 c) (by
      simp [u₀]
      exact Category.comp_id _ : u₀ ⟨2, hl⟩ = u₁ ⟨2, hl⟩))).trans
      (Category.comp_id _)
  · ext j : 3
    exact Fin.ext (key j).2.symm
  · exact absurd rfl hl
  · exact ((congrArg (· ≫ 𝟙 c) (by
      simp [u₀]
      exact Category.comp_id _ : u₀ ⟨2, hl⟩ = u₁ ⟨2, hl⟩))).trans
      ((Category.comp_id _).trans h2)

/-- The comparison of restriction with the homotopy fibre product at one length of strings. -/
noncomputable def glueComparisonHofib (hX : IsInjectivelyFibrant X) (a b : ℕ) :
    ((X.directionFamily 1).obj (cellIndex 1 (a + 1) c)).obj (op ⦋b⦌) ⟶
      haveI := kanComplex_cell hX 1 0 c b
      homotopyFiberProduct (Z := ((X.directionFamily 1).obj (cellIndex 1 0 c)).obj (op ⦋b⦌))
        (((X.directionFamily 1).map (lastIndex a c)).app (op ⦋b⦌))
        (((X.directionFamily 1).map (firstIndex c)).app (op ⦋b⦌)) :=
  haveI := kanComplex_cell hX 1 0 c b
  homotopyFiberProduct.lift (((X.directionFamily 1).map (frontIndex a c)).app (op ⦋b⦌))
    (((X.directionFamily 1).map (backIndex a c)).app (op ⦋b⦌)) (by
      rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp,
        frontIndex_lastIndex])

variable {P}

/-- The comparison is the one of the spaces of strings. -/
theorem glueMap_hofibMap (hX : IsInjectivelyFibrant X) (a b : ℕ) :
    haveI := kanComplex_coreNerve (P.cat 1 0 b, op c)
    haveI := kanComplex_cell hX 1 0 c b
    P.glueMap (op c) a b ≫ hofibMap
      (Z' := ((X.directionFamily 1).obj (cellIndex 1 0 c)).obj (op ⦋b⦌))
      (P.columnUnit_natural c η (𝟙 (SegalGamma.mk 1)) (SimplexCategory.const ⦋0⦌ ⦋a⦌
          (Fin.last a)) b)
      (P.columnUnit_natural c η (𝟙 (SegalGamma.mk 1)) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) b) =
      P.columnUnit c η 1 (a + 1) b ≫ glueComparisonHofib c hX a b := by
  have := kanComplex_coreNerve (P.cat 1 0 b, op c)
  have := kanComplex_cell hX 1 0 c b
  have hf := P.columnUnit_natural c η (𝟙 (SegalGamma.mk 1)) (SimplicialSpace.frontIncl a 1) b
  have hb := P.columnUnit_natural c η (𝟙 (SegalGamma.mk 1)) (SimplicialSpace.backIncl a 1) b
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    HomotopyFiberProductSimplex.ext ?_ ?_ ?_
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hf l) x
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hb l) x
  · refine (hofibMap_path
      (P.columnUnit_natural c η (𝟙 (SegalGamma.mk 1)) (SimplexCategory.const ⦋0⦌ ⦋a⦌
          (Fin.last a)) b)
      (P.columnUnit_natural c η (𝟙 (SegalGamma.mk 1)) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) b)
      _).trans ((Category.assoc _ _ _).trans
      (congrArg (fst _ _ ≫ ·) ((SSet.yonedaEquiv_symm_comp _ _).trans
        (congrArg SSet.yonedaEquiv.symm ?_))))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (P.columnUnit_natural c η (𝟙 (SegalGamma.mk 1)) (SimplexCategory.const ⦋0⦌ ⦋a⦌
          (Fin.last a)) b) l) _).trans
        (congrArg ((((X.directionFamily 1).map (lastIndex a c)).app (op ⦋b⦌)).app l)
          (ConcreteCategory.congr_hom (NatTrans.congr_app hf l) x))

variable {c η} (hs : P.IsSegalDiagram) (h : P.IsStringDiagram) (hX : IsInjectivelyFibrant X)
  (hη : IsLevelwiseWeakEquivalence η)

include hX in
/-- Restriction to the last vertex is an injective fibration. -/
theorem isInjectiveFibration_lastIndex (a : ℕ) :
    IsInjectiveFibration ((X.directionFamily 1).map (lastIndex a c)) := by
  have : Mono (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)) :=
    SimplexCategory.mono_iff_injective.2 fun i j _ ↦ Subsingleton.elim (α := Fin 1) i j
  exact GammaSpace.isInjectiveFibration_map hX _ (injective_restrictIndex_indexMap c _ _)

/-- The comparison of the fibre product of restrictions at one length with the homotopy fibre
product. -/
noncomputable def pullbackHofib (hX : IsInjectivelyFibrant X) (a b : ℕ) :
    (pullback ((X.directionFamily 1).map (lastIndex a c))
        ((X.directionFamily 1).map (firstIndex c))).obj (op ⦋b⦌) ⟶
      haveI := kanComplex_cell hX 1 0 c b
      homotopyFiberProduct (((X.directionFamily 1).map (lastIndex a c)).app (op ⦋b⦌))
        (((X.directionFamily 1).map (firstIndex c)).app (op ⦋b⦌)) :=
  haveI := kanComplex_cell hX 1 0 c b
  homotopyFiberProduct.lift
    ((pullback.fst ((X.directionFamily 1).map (lastIndex a c))
      ((X.directionFamily 1).map (firstIndex c))).app (op ⦋b⦌))
    ((pullback.snd ((X.directionFamily 1).map (lastIndex a c))
      ((X.directionFamily 1).map (firstIndex c))).app (op ⦋b⦌))
    (NatTrans.congr_app pullback.condition _)

/-- The comparison is a weak equivalence. -/
theorem isWeakEquivalence_pullbackHofib (a b : ℕ) :
    IsWeakEquivalence (pullbackHofib (c := c) hX a b) := by
  have := kanComplex_cell hX 1 0 c b
  have : Fibration (((X.directionFamily 1).map (lastIndex a c)).app (op ⦋b⦌)) :=
    (isInjectiveFibration_lastIndex hX a).fibration_app _
  exact isWeakEquivalence_pullback_lift (((X.directionFamily 1).map (lastIndex a c)).app (op ⦋b⦌))
    (((X.directionFamily 1).map (firstIndex c)).app (op ⦋b⦌))
    ((IsPullback.of_hasPullback ((X.directionFamily 1).map (lastIndex a c))
      ((X.directionFamily 1).map (firstIndex c))).map ((evaluation _ _).obj (op ⦋b⦌)))

/-- Restriction followed by the comparison. -/
theorem restrictionComparison_pullbackHofib (a b : ℕ) :
    (GammaSpace.restrictionComparison 1 X (frontIndex_lastIndex c a)).app (op ⦋b⦌) ≫
      pullbackHofib hX a b = glueComparisonHofib c hX a b := by
  have := kanComplex_cell hX 1 0 c b
  let q₁ := (X.directionFamily 1).map (lastIndex a c)
  let q₂ := (X.directionFamily 1).map (firstIndex c)
  have h₁ : (GammaSpace.restrictionComparison 1 X (frontIndex_lastIndex c a)).app (op ⦋b⦌) ≫
      (pullback.fst q₁ q₂).app (op ⦋b⦌) =
        ((X.directionFamily 1).map (frontIndex a c)).app (op ⦋b⦌) := by
    rw [← NatTrans.comp_app, GammaSpace.restrictionComparison, pullback.lift_fst]
  have h₂ : (GammaSpace.restrictionComparison 1 X (frontIndex_lastIndex c a)).app (op ⦋b⦌) ≫
      (pullback.snd q₁ q₂).app (op ⦋b⦌) =
        ((X.directionFamily 1).map (backIndex a c)).app (op ⦋b⦌) := by
    rw [← NatTrans.comp_app, GammaSpace.restrictionComparison, pullback.lift_snd]
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    HomotopyFiberProductSimplex.ext ?_ ?_ ?_
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ l) x
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₂ l) x
  · exact congrArg (fun y ↦ fst _ _ ≫ SSet.yonedaEquiv.symm y)
      (congrArg ((q₁.app (op ⦋b⦌)).app l)
        (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ l) x))

include hs h hX hη in
/-- Restriction from `[a + 1]` to `[a]` and `[1]` over their common vertex is surjective on
objects. -/
theorem surjective_restrictionComparison_glue (a : ℕ) :
    Function.Surjective (((GammaSpace.restrictionComparison 1 X
      (frontIndex_lastIndex c a)).app (op ⦋0⦌)).app (op ⦋0⦌)) := by
  have := kanComplex_cell hX 1 0 c 0
  have := kanComplex_cell hX 1 1 c 0
  have := kanComplex_cell hX 1 a c 0
  let j := pullbackHofib (c := c) hX a 0
  have hj : IsWeakEquivalence j := isWeakEquivalence_pullbackHofib hX a 0
  have e := restrictionComparison_pullbackHofib (c := c) hX a 0
  let F := GammaSpace.restrictionComparison 1 X (frontIndex_lastIndex c a)
  have hF : IsInjectiveFibration F :=
    GammaSpace.isInjectiveFibration_restriction hX _ (cutsOut_glue c a)
  have := hF.fibration_app (op ⦋0⦌)
  have : SSet.KanComplex ((pullback ((X.directionFamily 1).map (lastIndex a c))
      ((X.directionFamily 1).map (firstIndex c))).obj (op ⦋0⦌)) := by
    have : Fibration (((X.directionFamily 1).map (lastIndex a c)).app (op ⦋0⦌)) :=
      (isInjectiveFibration_lastIndex hX a).fibration_app _
    have pb := (IsPullback.of_hasPullback ((X.directionFamily 1).map (lastIndex a c))
      ((X.directionFamily 1).map (firstIndex c))).map ((evaluation _ _).obj (op ⦋0⦌))
    have : Fibration (((evaluation _ SSet.{w}).obj (op ⦋0⦌)).map
        ((X.directionFamily 1).map (lastIndex a c))) := this
    have : Fibration ((pullback.snd ((X.directionFamily 1).map (lastIndex a c))
        ((X.directionFamily 1).map (firstIndex c))).app (op ⦋0⦌)) :=
      (SSet.modelCategoryQuillen.fibration_iff _).2 (MorphismProperty.of_isPullback pb
        ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance))
    exact isFibrant_of_fibration ((pullback.snd ((X.directionFamily 1).map (lastIndex a c))
      ((X.directionFamily 1).map (firstIndex c))).app (op ⦋0⦌))
  refine surjective_app_of_surjective_mapπ₀ (F.app (op ⦋0⦌)) fun y ↦ ?_
  have := kanComplex_coreNerve (P.cat 1 0 0, op c)
  have := kanComplex_coreNerve (P.cat 1 a 0, op c)
  have := kanComplex_coreNerve (P.cat 1 1 0, op c)
  have hζ : IsWeakEquivalence (hofibMap
      (Z' := ((X.directionFamily 1).obj (cellIndex 1 0 c)).obj (op ⦋0⦌))
      (P.columnUnit_natural c η (𝟙 (SegalGamma.mk 1)) (SimplexCategory.const ⦋0⦌ ⦋a⦌
          (Fin.last a)) 0)
      (P.columnUnit_natural c η (𝟙 (SegalGamma.mk 1)) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) 0)) :=
    isWeakEquivalence_hofibMap _ _ (hη _) (hη _) (hη _)
  obtain ⟨z, hz⟩ := hζ.bijective_mapπ₀.2 (SSet.mapπ₀ j y)
  obtain ⟨t, rfl⟩ := hs.surjective_mapπ₀_glueMap (op c) h a z
  refine ⟨SSet.mapπ₀ (P.columnUnit c η 1 (a + 1) 0) t, hj.bijective_mapπ₀.1 ?_⟩
  rw [← hz]
  induction t with
  | mk t =>
    simp only [SSet.mapπ₀_mk]
    refine congrArg SSet.π₀.mk ?_
    have e' := glueMap_hofibMap c η hX a 0
    rw [← e] at e'
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app e' (op ⦋0⦌)) t).symm

variable (c) in
/-- The ends of a point of the homotopy fibre product in the replacement. -/
noncomputable def hofibEndMap (hX : IsInjectivelyFibrant X) (a : ℕ) (i : Fin 2) :
    haveI := kanComplex_cell hX 1 0 c 0
    haveI := kanComplex_cell hX 1 0 c 1
    homotopyFiberProduct (((X.directionFamily 1).map (lastIndex a c)).app (op ⦋1⦌))
        (((X.directionFamily 1).map (firstIndex c)).app (op ⦋1⦌)) ⟶
      homotopyFiberProduct (((X.directionFamily 1).map (lastIndex a c)).app (op ⦋0⦌))
        (((X.directionFamily 1).map (firstIndex c)).app (op ⦋0⦌)) :=
  haveI := kanComplex_cell hX 1 0 c 0
  haveI := kanComplex_cell hX 1 0 c 1
  hofibMap
    (((X.directionFamily 1).map (lastIndex a c)).naturality (SimplexCategory.δ i).op).symm
    (((X.directionFamily 1).map (firstIndex c)).naturality (SimplexCategory.δ i).op).symm

include hX in
/-- The comparisons commute with the ends. -/
theorem pullbackHofib_hofibEndMap (a : ℕ) (i : Fin 2) :
    (pullback ((X.directionFamily 1).map (lastIndex a c))
      ((X.directionFamily 1).map (firstIndex c))).map (SimplexCategory.δ i).op ≫
        pullbackHofib hX a 0 = pullbackHofib hX a 1 ≫ hofibEndMap c hX a i := by
  have := kanComplex_cell hX 1 0 c 0
  have := kanComplex_cell hX 1 0 c 1
  let q₁ := (X.directionFamily 1).map (lastIndex a c)
  let q₂ := (X.directionFamily 1).map (firstIndex c)
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    HomotopyFiberProductSimplex.ext ?_ ?_ ?_
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((pullback.fst q₁ q₂).naturality (SimplexCategory.δ i).op) l) x
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((pullback.snd q₁ q₂).naturality (SimplexCategory.δ i).op) l) x
  · refine Eq.trans ?_ (hofibMap_path
      (((X.directionFamily 1).map (lastIndex a c)).naturality (SimplexCategory.δ i).op).symm
      (((X.directionFamily 1).map (firstIndex c)).naturality (SimplexCategory.δ i).op).symm _).symm
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (fst _ _ ≫ ·) (SSet.yonedaEquiv_symm_comp _ _))).symm
    refine congrArg (fun y ↦ fst _ _ ≫ SSet.yonedaEquiv.symm y) ?_
    exact (congrArg ((q₁.app _).app l) (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((pullback.fst q₁ q₂).naturality (SimplexCategory.δ i).op) l) x)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app
          (q₁.naturality (SimplexCategory.δ i).op) l) _)

include hs h hX hη in
/-- Restriction from `[a + 1]` to `[a]` and `[1]` over their common vertex is trivial on edges
relative to their ends. -/
theorem rlp_relativeRestriction_glue (a : ℕ) :
    (MorphismProperty.monomorphisms SSet.{w}).rlp
      (SimplicialSpace.relativeRestriction
        (GammaSpace.restrictionComparison 1 X (frontIndex_lastIndex c a))
        (∂Δ[1] : SSet.Subcomplex Δ[1]).ι) := by
  let F := GammaSpace.restrictionComparison 1 X (frontIndex_lastIndex c a)
  have hF : IsInjectiveFibration F :=
    GammaSpace.isInjectiveFibration_restriction hX _ (cutsOut_glue c a)
  have hdX : ((X.directionFamily 1).obj (cellIndex 1 (a + 1) c)).IsDiscretelyFibrant :=
    MultiSimplicialSpace.isDiscretelyFibrant_direction (hX.gammaLevel _) 1 _
  have hdY : (pullback ((X.directionFamily 1).map (lastIndex a c))
      ((X.directionFamily 1).map (firstIndex c))).IsDiscretelyFibrant := by
    have hd₂ : ((X.directionFamily 1).obj (cellIndex 1 1 c)).IsDiscretelyFibrant :=
      MultiSimplicialSpace.isDiscretelyFibrant_direction (hX.gammaLevel _) 1 _
    refine SimplicialSpace.IsDiscreteFibration.isDiscretelyFibrant
      (F := pullback.snd ((X.directionFamily 1).map (lastIndex a c))
        ((X.directionFamily 1).map (firstIndex c))) ?_ hd₂
    refine SimplicialSpace.IsDiscreteFibration.of_isInjectiveFibration fun S T i hi hw ↦ ?_
    have := isInjectiveFibration_lastIndex (c := c) hX a i hi hw
    infer_instance
  have k₀ := kanComplex_cell hX 1 0 c 0
  have k₁ := kanComplex_cell hX 1 0 c 1
  have := kanComplex_cell hX 1 (a + 1) c 0
  have := kanComplex_cell hX 1 (a + 1) c 1
  have := kanComplex_cell hX 1 a c 0
  have := kanComplex_cell hX 1 a c 1
  have := kanComplex_cell hX 1 1 c 0
  have := kanComplex_cell hX 1 1 c 1
  have := kanComplex_coreNerve (P.cat 1 0 0, op c)
  have := kanComplex_coreNerve (P.cat 1 0 1, op c)
  have := kanComplex_coreNerve (P.cat 1 (a + 1) 1, op c)
  have := kanComplex_coreNerve (P.cat 1 (a + 1) 0, op c)
  have := kanComplex_coreNerve (P.cat 1 a 0, op c)
  have := kanComplex_coreNerve (P.cat 1 a 1, op c)
  have := kanComplex_coreNerve (P.cat 1 1 0, op c)
  have := kanComplex_coreNerve (P.cat 1 1 1, op c)
  have hk₀ := kanComplex_homotopyFiberProduct
    (((X.directionFamily 1).map (lastIndex a c)).app (op ⦋0⦌))
    (((X.directionFamily 1).map (firstIndex c)).app (op ⦋0⦌))
  have hk₁ := kanComplex_homotopyFiberProduct
    (((X.directionFamily 1).map (lastIndex a c)).app (op ⦋1⦌))
    (((X.directionFamily 1).map (firstIndex c)).app (op ⦋1⦌))
  have := kanComplex_homotopyFiberProduct (P.lastMap (op c) a 0) (P.firstMap (op c) 0)
  have := kanComplex_homotopyFiberProduct (P.lastMap (op c) a 1) (P.firstMap (op c) 1)
  have : ∀ b, SSet.KanComplex ((pullback ((X.directionFamily 1).map (lastIndex a c))
      ((X.directionFamily 1).map (firstIndex c))).obj b) := fun b ↦ by
    have := hdY.kanComplex_mapSpace (SSet.stdSimplex.{w}.obj b.unop)
    exact isFibrant_of_fibration (SimplicialSpace.evalStd b.unop _).inv
  have := kanComplex_pi (K := fun _ : Fin 2 ↦ coreNerve.{w}.obj (P.cat 1 (a + 1) 0, op c))
    fun _ ↦ kanComplex_coreNerve _
  have := kanComplex_pi (K := fun _ : Fin 2 ↦ P.gluingSpace (op c) a 0) fun _ ↦ inferInstance
  have := kanComplex_tensor (X := ((X.directionFamily 1).obj (cellIndex 1 (a + 1) c)).obj (op ⦋0⦌))
    (Y := ((X.directionFamily 1).obj (cellIndex 1 (a + 1) c)).obj (op ⦋0⦌))
  let Q := pullback ((X.directionFamily 1).map (lastIndex a c))
    ((X.directionFamily 1).map (firstIndex c))
  have := kanComplex_tensor (X := Q.obj (op ⦋0⦌)) (Y := Q.obj (op ⦋0⦌))
  have := kanComplex_tensor (X := homotopyFiberProduct
      (((X.directionFamily 1).map (lastIndex a c)).app (op ⦋0⦌))
      (((X.directionFamily 1).map (firstIndex c)).app (op ⦋0⦌)))
    (Y := homotopyFiberProduct
      (((X.directionFamily 1).map (lastIndex a c)).app (op ⦋0⦌))
      (((X.directionFamily 1).map (firstIndex c)).app (op ⦋0⦌)))
  let pairC := lift (Pi.π (fun _ : Fin 2 ↦ coreNerve.{w}.obj (P.cat 1 (a + 1) 0, op c)) 0)
    (Pi.π (fun _ : Fin 2 ↦ coreNerve.{w}.obj (P.cat 1 (a + 1) 0, op c)) 1)
  let pairG := lift (Pi.π (fun _ : Fin 2 ↦ P.gluingSpace (op c) a 0) 0)
    (Pi.π (fun _ : Fin 2 ↦ P.gluingSpace (op c) a 0) 1)
  let l := fun b ↦ glueComparisonHofib c hX a b
  let ζ : ∀ b : ℕ, P.gluingSpace (op c) a b ⟶
      haveI := kanComplex_cell hX 1 0 c b
      homotopyFiberProduct (((X.directionFamily 1).map (lastIndex a c)).app (op ⦋b⦌))
        (((X.directionFamily 1).map (firstIndex c)).app (op ⦋b⦌)) := fun b ↦
    haveI := kanComplex_coreNerve (P.cat 1 0 b, op c)
    haveI := kanComplex_cell hX 1 0 c b
    hofibMap (Z' := ((X.directionFamily 1).obj (cellIndex 1 0 c)).obj (op ⦋b⦌))
    (P.columnUnit_natural c η (𝟙 (SegalGamma.mk 1)) (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)) b)
    (P.columnUnit_natural c η (𝟙 (SegalGamma.mk 1)) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) b)
  have hend : ∀ i : Fin 2, P.gluingEndMap (op c) a i ≫ ζ 0 = ζ 1 ≫ hofibEndMap c hX a i :=
    fun i ↦ (hofibMap_comp _ _ _ _).trans ((hofibMap_congr (P.columnUnit_endMap c η i)
      (P.columnUnit_endMap c η i) (P.columnUnit_endMap c η i)).trans
        (hofibMap_comp _ _ _ _).symm)
  have hl : ∀ i : Fin 2, ((X.directionFamily 1).obj (cellIndex 1 (a + 1) c)).map
      (SimplexCategory.δ i).op ≫ l 0 = l 1 ≫ hofibEndMap c hX a i := fun i ↦ by
    refine Eq.trans ?_ ((congrArg (· ≫ _) (restrictionComparison_pullbackHofib hX a 1).symm).trans
      ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (pullbackHofib_hofibEndMap hX a i).symm).trans
        (Category.assoc _ _ _).symm))).symm
    exact ((congrArg (_ ≫ ·) (restrictionComparison_pullbackHofib hX a 0).symm).trans
      (Category.assoc _ _ _).symm).trans (congrArg (· ≫ _) (F.naturality _))
  refine SimplicialSpace.rlp_relativeRestriction_of_isHomotopyPullback
    (SimplicialSpace.IsDiscreteFibration.of_isInjectiveFibration hF) hdX hdY
    (w := CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)) ?_
  have hM : IsHomotopyPullback
      (f := l 0 ⊗ₘ l 0) (g := lift (hofibEndMap c hX a 0) (hofibEndMap c hX a 1))
      (SimplicialSpace.edgeEnds ((X.directionFamily 1).obj (cellIndex 1 (a + 1) c))) (l 1)
      (CartesianMonoidalCategory.hom_ext _ _ (by simpa using hl 0) (by simpa using hl 1)) := by
    have := isIso_piPair (coreNerve.{w}.obj (P.cat 1 (a + 1) 0, op c))
    have := isIso_piPair (P.gluingSpace (op c) a 0)
    refine (isHomotopyPullback_iff_of_isWeakEquivalence (d := P.columnUnit c η 1 (a + 1) 1)
      (a := pairC ≫ (P.columnUnit c η 1 (a + 1) 0 ⊗ₘ P.columnUnit c η 1 (a + 1) 0)) (b := ζ 1)
      (c := pairG ≫ (ζ 0 ⊗ₘ ζ 0)) ?_ ?_ ?_ ?_ (hη _)
      ((IsWeakEquivalence.of_isIso pairC).comp (IsWeakEquivalence.tensorHom (hη _) (hη _)))
      (isWeakEquivalence_hofibMap _ _ (hη _) (hη _) (hη _))
      ((IsWeakEquivalence.of_isIso pairG).comp (IsWeakEquivalence.tensorHom
        (isWeakEquivalence_hofibMap _ _ (hη _) (hη _) (hη _))
        (isWeakEquivalence_hofibMap _ _ (hη _) (hη _) (hη _))))).1
      (hs.isHomotopyPullback_glue (op c) h a)
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simpa [pairC] using P.columnUnit_endMap c η _
    · exact glueMap_hofibMap c η hX a 1
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simpa [pairC, pairG, ζ, l] using congrArg
          (Pi.π (fun _ : Fin 2 ↦ coreNerve.{w}.obj (P.cat 1 (a + 1) 0, op c)) _ ≫
              ·) (glueMap_hofibMap c η hX a 0)
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simpa [pairG] using hend _
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (d := 𝟙 _) (a := 𝟙 _)
    (b := pullbackHofib hX a 1) (c := pullbackHofib hX a 0 ⊗ₘ pullbackHofib hX a 0)
    (by simp) (by simpa [l] using restrictionComparison_pullbackHofib (c := c) hX a 1) ?_ ?_
    (IsWeakEquivalence.of_isIso _) (IsWeakEquivalence.of_isIso _)
    (isWeakEquivalence_pullbackHofib hX a 1)
    (IsWeakEquivalence.tensorHom (isWeakEquivalence_pullbackHofib hX a 0)
      (isWeakEquivalence_pullbackHofib hX a 0))).2 hM
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simpa [l] using congrArg (_ ≫ ·) (restrictionComparison_pullbackHofib (c := c) hX a 0)
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simpa using pullbackHofib_hofibEndMap hX a _

end TensorMoritaDiagram

end BraidedDualizability.BrTensModel.Universe
