/-
Tests for `Canon.TensorCat.TC.Presentation.MoritaTC`.
-/
import Canon.HigherCat.DwyerKan.Sanity
import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence
import Canon.Lemmas.ComparisonTheorems.TCPresentation.FirstPower.Points
import Canon.Lemmas.ComparisonTheorems.TCPresentation.RexOp.SymmetricMonoidal
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.RowsAmbient
import Canon.Lemmas.HigherCat.RowsAmbientValues
import Canon.Lemmas.HigherCat.SegalSpaceIso
import Canon.Lemmas.SSet.UliftWeakEquivalence
import Canon.TensorCat.TC.Presentation.CellPart.Sanity
import Canon.TensorCat.TC.Presentation.ChainRows.Sanity
import Canon.TensorCat.TC.Presentation.MoritaTC
import Canon.TensorCat.TC.Presentation.TensorAlgebra.Sanity
import Canon.Lemmas.ComparisonTheorems.TCPresentation.RexOp.Equivalence
import Canon.Lemmas.TensorCat.Dual.ImperfectProduct
import Canon.TensorCat.TC.Presentation.MoritaTC.Witnesses.CommutativeAlgebra
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Compatible.FirstRow

/-!
# Tests for the 3-category of finite tensor categories

* The objects and the 1-morphisms of the Morita category of the finitely cocomplete linear
  categories are the algebras and the bimodules in the monoidal infinity-category of these
  categories, and its higher morphisms are the strong morphisms.  The finite tensor categories and
  the finite bimodule categories are among them, and there are others: over a field that is not
  perfect also a product of two finite tensor categories.
* The objects and the 1-morphisms of the symmetric monoidal 3-category `TC`, read in this Morita
  category, are finite tensor categories and finite bimodule categories.  Equal objects have
  equivalent underlying linear categories, with the same unit object.
* The 3-category `TC` is determined up to equivalence, it is complete, and not every family of Kan
  complexes is one.
-/

namespace ComparisonTheorems.TCPresentation.MoritaTCSanity

universe v w

open CategoryTheory SSet Simplicial Opposite HigherCat InfinityCat TensorCat
open Published2.DuskinNerve
open scoped MonoidalCategory TensorProduct

/-! ### Algebras in rows -/

/-- The `Γ`-objects that embed as the composite algebras in given rows are those that the Morita
category of these rows is made of. -/
theorem isAlgRows_iff {m n : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{v}}
    (π : 𝒱 ⟶ (Functor.const _).obj NFin.{v})
    (Y : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 1 + m)) :
    IsAlgRows π n Y ↔ ∃ ι : Y ⟶ rowsAmbient 𝒱 n, IsAlgRowsEmbedding π ι :=
  Iff.rfl

/-- The targets of the maps that exhibit the symmetric monoidal 3-category of algebras in `Rex_k`
are the Morita categories of the rows of `Rex_k`: the completions of the 3-fold Segal spaces that
underlie the composite algebras in these rows. -/
theorem exists_isAlgStrongRex_iff (k : Type w) [Field k]
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)) :
    (∃ (Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1))
        (ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1) (i : Y ⋙ underlyingSegal (1 + 1 + 1) ⟶ B),
        IsAlgStrongRex k ι i) ↔
      ∃ (Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1))
        (i : Y ⋙ underlyingSegal (1 + 1 + 1) ⟶ B),
        IsAlgRows (rexProj k) 1 Y ∧ ∀ m, IsCompletion (i.app m) := by
  constructor
  · rintro ⟨Y, ι, i, hι, hi⟩
    exact ⟨Y, i, ⟨ι, hι⟩, hi⟩
  · rintro ⟨Y, i, ⟨ι, hι⟩, hi⟩
    exact ⟨Y, ι, i, hι, hi⟩

/-- The functor `B` is the Morita category of the rows of `Rex_k`, which asks that the monoidal
infinity-category underlying `Rex_k` has good relative tensor products and that `B` is a completion
of the composite algebras in these rows, exactly when `Rex_k` has good relative tensor products and
`B` is the symmetric monoidal 3-category of algebras in `Rex_k`. -/
theorem isMoritaRows_iff {k : Type w} [Field k]
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)) :
    ((∀ (D : SSet.{w + 2}) (r : D ⟶ NDelta.{w + 2} 1),
        IsDeltaOfSymmetric ((rexProj k).app (op (zeroIndex 1))) r →
          HasGoodRelativeTensorProducts r) ∧
      ∃ (Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1))
        (i : Y ⋙ underlyingSegal (1 + 1 + 1) ⟶ B),
        IsAlgRows (rexProj k) 1 Y ∧ ∀ m, IsCompletion (i.app m)) ↔
      (∀ (D : SSet.{w + 2}) (r : D ⟶ NDelta.{w + 2} 1),
        IsDeltaOfSymmetric ((rexProj k).app (op (zeroIndex 1))) r →
          HasGoodRelativeTensorProducts r) ∧
      ∃ (Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1))
        (ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1) (i : Y ⋙ underlyingSegal (1 + 1 + 1) ⟶ B),
        IsAlgStrongRex k ι i :=
  and_congr Iff.rfl (exists_isAlgStrongRex_iff k B).symm

/-- If the rows of `Rex_k` present a symmetric monoidal `(∞, 2)`-category `S`, and its underlying
monoidal infinity-category has good relative tensor products, then the symmetric monoidal 3-category
of algebras in `Rex_k` is the even higher Morita category of `S`. -/
theorem isEvenHigherMoritaGamma_of_isAlgStrongRex {k : Type w} [Field k]
    (hg : ∀ (D : SSet.{w + 2}) (r : D ⟶ NDelta.{w + 2} 1),
      IsDeltaOfSymmetric ((rexProj k).app (op (zeroIndex 1))) r → HasGoodRelativeTensorProducts r)
    {Y B : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
    {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1} {i : Y ⋙ underlyingSegal (1 + 1 + 1) ⟶ B}
    (h : IsAlgStrongRex k ι i) {S : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1)}
    (hS : IsRowPresentation (rexProj k) S) : IsEvenHigherMoritaGamma S 1 B :=
  ⟨_, rexProj k, hS, hg, Y, i, ⟨ι, h.1⟩, h.2⟩

/-! ### Paths between algebras -/

/-- The value at `p` of the first algebra of a chain of algebras in a row. -/
theorem firstValue_app {m n : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{v}}
    {K : Fin (n + 1 + m) → SimplexCategory}
    (p : (NDelta.over.{v} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))) _⦋0⦌)
    (y : (((rowsAmbient 𝒱 n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    (rowsAmbient.firstValue p).app _ y = (firstAlgebra y).app _ p :=
  evalVertex_comp_app _ _ _ y

/-- A map to the Duskin nerve of a bicategory sends composite algebras that a path joins to
equivalent objects. -/
theorem nonempty_equivalence_of_mk_eq_mk {m n : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{v}}
    {π : 𝒱 ⟶ (Functor.const _).obj NFin.{v}} {Y : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 1 + m)}
    {ι : Y ⟶ rowsAmbient 𝒱 n} (h : IsAlgRowsEmbedding π ι) {a : SegalGamma}
    {K : Fin (n + 1 + m) → SimplexCategory} {B : Type v} [Bicategory.{v, v} B]
    (ψ : ((rowsAmbient 𝒱 n).obj a).obj (op K) ⟶ duskinNerve B)
    {y y' : ((Y.obj a).obj (op K)) _⦋0⦌} (hy : SSet.π₀.mk y = SSet.π₀.mk y') :
    Nonempty (Bicategory.Equivalence (vertexObj (ψ.app _ (((ι.app a).app (op K)).app _ y)))
      (vertexObj (ψ.app _ (((ι.app a).app (op K)).app _ y')))) := by
  refine (equivalence_nonempty_equivalence.comap fun y =>
    vertexObj (ψ.app _ (((ι.app a).app (op K)).app _ y))).eqvGen_iff.1
      (((SSet.π₀.mk_eq_mk_iff _ _).1 hy).mono ?_)
  rintro y y' ⟨e⟩
  have he : ((ι.app a).app (op K)).app _ e.edge ∈
      (Subcomplex.range ((ι.app a).app (op K))).obj _ := ⟨_, rfl⟩
  rw [(h a K).2] at he
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := he
  let φ := (ihom (stdSimplex.{v}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n)))).map
      (rowAlg π n a _ _).ι ≫ ((algAmbient n).map (deltaPower (π.app
        (op ((dropFunctor (n + 1) m).obj K))) n a).ι).app (op ((takeFunctor (n + 1) m).obj K)) ≫ ψ
  have hφ : φ.app _ s.1 = ψ.app _ (((ι.app a).app (op K)).app _ e.edge) := congrArg (ψ.app _) hs
  have key := nonempty_equivalence_of_core φ s
  rwa [hφ, ← δ_naturality_apply, ← δ_naturality_apply, ← δ_naturality_apply, ← δ_naturality_apply,
    e.src_eq, e.tgt_eq] at key

section FirstAlgebras

open MonoidalCategory CartesianMonoidalCategory MapEdge

variable {m n : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{v + 1}}
  {K : Fin (n + 1 + m) → SimplexCategory}

variable (𝒱 K) in
/-- The map that sends a chain of algebras in a row to its first algebra. -/
noncomputable def firstAlgebras : ((rowsAmbient 𝒱 n).obj (1 : ℕ)).obj (op K) ⟶
    (ihom (NDelta.over.{v + 1} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K)))).obj
      (𝒱.obj (op ((dropFunctor (n + 1) m).obj K))) :=
  evalVertex _ (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)) ≫ (ihom _).map
    (fst _ _ ≫ evalVertex _ (nerveEquiv.symm (Under.mk (𝟙 (FinPtd.ofGamma.{v + 1}.obj (1 : ℕ))))))

/-- At a vertex, `firstAlgebras` is `firstAlgebra`. -/
theorem firstAlgebras_app (y : (((rowsAmbient 𝒱 n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    (firstAlgebras 𝒱 K).app _ y = mapVertex (firstAlgebra y) := by
  have h {A O V W : SSet.{v + 1}} (t : A _⦋0⦌) (p : W ⟶ V)
      (y : ((ihom A).obj ((ihom O).obj W)) _⦋0⦌) : (evalVertex _ t ≫ (ihom O).map p).app _ y =
        mapVertex ((homVertexEquiv _ _).symm (((homVertexEquiv _ _).symm y).app _ t) ≫ p) := by
    obtain ⟨g, rfl⟩ := (homVertexEquiv _ _).surjective y
    refine (congrArg (((ihom O).map p).app _) (evalVertex_homVertexEquiv g t)).trans ?_
    rw [Equiv.symm_apply_apply, ← homVertexEquiv_symm_map_app]
    exact ((homVertexEquiv _ _).apply_symm_apply _).symm
  exact (h _ _ y).trans (congrArg mapVertex
    ((Category.assoc _ _ _).symm.trans (StrongArrows.comp_evalVertex _ _)))

/-- Points that a path joins have equivalent first algebras, as diagrams in every bicategory. -/
theorem nonempty_equivalence_firstAlgebra {π : 𝒱 ⟶ (Functor.const _).obj NFin.{v + 1}}
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{v + 1} (n + 1 + m)} {ι : Y ⟶ rowsAmbient 𝒱 n}
    (h : IsAlgRowsEmbedding π ι) {B : Type (v + 1)} [Bicategory.{v, v} B]
    (φ : 𝒱.obj (op ((dropFunctor (n + 1) m).obj K)) ⟶ duskinNerve B) {O : SSet.{v + 1}}
    (θ : O ⟶ NDelta.over.{v + 1} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K)))
    {y y' : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌} (hy : SSet.π₀.mk y = SSet.π₀.mk y') :
    Nonempty (Bicategory.Equivalence (B := Diagrams O B)
      ⟨Diagram.homEquiv.symm (θ ≫ firstAlgebra (((ι.app (1 : ℕ)).app (op K)).app _ y) ≫ φ)⟩
      ⟨Diagram.homEquiv.symm (θ ≫ firstAlgebra (((ι.app (1 : ℕ)).app (op K)).app _ y') ≫ φ)⟩) := by
  have key := nonempty_equivalence_of_mk_eq_mk h (firstAlgebras 𝒱 K ≫ (ihom _).map φ ≫
    (MonoidalClosed.pre θ).app _ ≫ read O B) hy
  have h₁ (f) : ((ihom _).map φ ≫ (MonoidalClosed.pre θ).app _).app _ (mapVertex f) =
    mapVertex (θ ≫ f ≫ φ) := Functor.functorHom_ext fun _ _ => rfl
  have h₂ (z : (((rowsAmbient 𝒱 n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
      vertexObj ((firstAlgebras 𝒱 K ≫ (ihom _).map φ ≫ (MonoidalClosed.pre θ).app _ ≫
        read O B).app _ z) = ⟨Diagram.homEquiv.symm (θ ≫ firstAlgebra z ≫ φ)⟩ :=
    (congrArg (fun z => vertexObj (((ihom _).map φ ≫ (MonoidalClosed.pre θ).app _ ≫
      read O B).app _ z)) (firstAlgebras_app z)).trans (congrArg vertexObj
        ((congrArg ((read O B).app _) (h₁ _)).trans (read_app_mapVertex _)))
  rwa [h₂, h₂] at key

end FirstAlgebras

/-- Two isomorphisms between tuples of ordinals are equal. -/
theorem shapeIso_unique {r : ℕ} {I J : Fin r → SimplexCategory} (g g' : I ≅ J) :
    g.hom = g'.hom := by
  funext t
  have e : (g ≪≫ g'.symm).hom t = 𝟙 (I t) := by
    have : IsIso ((g ≪≫ g'.symm).hom t) :=
      inferInstanceAs (IsIso ((Pi.eval _ t).map (g ≪≫ g'.symm).hom))
    exact SimplexCategory.eq_id_of_isIso _
  have e' : g.hom = (g ≪≫ g'.symm).hom ≫ g'.hom := by simp
  rw [e']
  exact (congrArg (· ≫ g'.hom t) e).trans (Category.id_comp _)

variable {k : Type w} [Field k] {Y Y' C : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1} {ι' : Y' ⟶ rowsAmbient (rows (RexOp.{w} k)) 1}
  {K : Fin (1 + 1 + 1) → SimplexCategory}

/-- Two algebras that are equivalent to the same point are equivalent diagrams. -/
theorem nonempty_equivalence_of_isEquivalentToAlgebra (h : IsAlgRowsEmbedding (rexProj k) ι)
    {y : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌} {J : Fin 1 → SimplexCategory}
    {a a' : RexAlgebra.{w} k J} (ha : IsEquivalentToAlgebra ι y a)
    (ha' : IsEquivalentToAlgebra ι y a') :
    Nonempty (Bicategory.Equivalence (B := Diagrams (NDelta.over.{w + 2} J) (RexOp.{w} k))
      ⟨Diagram.homEquiv.symm a.toHom⟩ ⟨Diagram.homEquiv.symm a'.toHom⟩) := by
  obtain ⟨y₁, g, h₁, e₁⟩ := ha
  obtain ⟨y₂, g', h₂, e₂⟩ := ha'
  have key := nonempty_equivalence_firstAlgebra h (firstNerve (RexOp.{w} k) _)
    ((NDelta.overFunctor 1).map g.inv) (h₁.symm.trans h₂)
  have e (b : NDelta.over.{w + 2} J ⟶ duskinNerve (RexOp.{w} k)) :
      (NDelta.overFunctor 1).map g.inv ≫ (NDelta.overFunctor 1).map g.hom ≫ b = b :=
    ((NDelta.overFunctor 1).mapIso g).inv_hom_id_assoc b
  rw [← (congrArg (_ ≫ ·) e₁).trans (e a.toHom),
    ← (congrArg (_ ≫ ·) (e₂.trans (by rw [shapeIso_unique g g']))).trans (e a'.toHom)]
  exact key

/-- Points that a path joins are equivalent to the same algebras. -/
theorem isEquivalentToAlgebra_congr {y z : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌}
    (h : SSet.π₀.mk y = SSet.π₀.mk z) {J : Fin 1 → SimplexCategory} (a : RexAlgebra.{w} k J) :
    IsEquivalentToAlgebra ι y a ↔ IsEquivalentToAlgebra ι z a :=
  ⟨fun ⟨y', g, hy, ha⟩ => ⟨y', g, h.symm.trans hy, ha⟩,
    fun ⟨y', g, hy, ha⟩ => ⟨y', g, h.trans hy, ha⟩⟩

/-- If no path joins two different points, the points that are equivalent to the algebra `a` are
those whose own algebra is `a`, up to an isomorphism of shapes. -/
theorem isEquivalentToAlgebra_iff_of_injective
    (h : Function.Injective fun y : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌ => SSet.π₀.mk y)
    (y : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌) {J : Fin 1 → SimplexCategory}
    (a : RexAlgebra.{w} k J) :
    IsEquivalentToAlgebra ι y a ↔ ∃ g : (initFunctor 1).obj ((takeFunctor (1 + 1) 1).obj K) ≅ J,
      firstAlgebra (((ι.app (1 : ℕ)).app (op K)).app _ y) ≫ firstNerve _ _ =
        (NDelta.overFunctor 1).map g.hom ≫ a.toHom := by
  constructor
  · rintro ⟨y', g, hy, ha⟩
    obtain rfl := h hy
    exact ⟨g, ha⟩
  · rintro ⟨g, ha⟩
    exact ⟨y, g, rfl, ha⟩

/-! ### The objects and the 1-morphisms -/

variable {B : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {i : Y ⋙ underlyingSegal (1 + 1 + 1) ⟶ B}

attribute [local instance] preadditiveCollageHom linearCollageHom in
/-- Two finite tensor categories whose algebras are equivalent to the same point have equivalent
underlying linear categories, by an equivalence that preserves the unit object. -/
theorem exists_isEquivalence_of_isEquivalentToAlgebra (h : IsAlgStrongRex k ι i)
    {y : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌} {C D : FinTensorCat.{w, w, w + 1} k}
    (hC : IsEquivalentToAlgebra ι y (tensorAlgebra C))
    (hD : IsEquivalentToAlgebra ι y (tensorAlgebra D)) :
    ∃ F : C.carrier ⥤ D.carrier, F.IsEquivalence ∧ rexFunctors k C.carrier D.carrier F ∧
      Nonempty (F.obj (𝟙_ C.carrier) ≅ 𝟙_ D.carrier) :=
  (nonempty_equivalence_of_isEquivalentToAlgebra h.1 hC hD).elim
    ((hasRightExactComposition_single C).exists_isEquivalence_unit
      (hasRightExactComposition_single D))

attribute [local instance] preadditiveCollageHom linearCollageHom in
/-- Two finite bimodule categories whose bimodules are equivalent to the same point have equivalent
underlying linear categories, and so have the finite tensor categories that act on them. -/
theorem exists_isEquivalence_of_isEquivalentToBimodule (h : IsAlgStrongRex k ι i)
    {y : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌} {C D C' D' : FinTensorCat.{w, w, w + 1} k}
    {M : FinBimodCat k C D} {M' : FinBimodCat k C' D'}
    (hM : IsEquivalentToAlgebra ι y (bimoduleAlgebra M))
    (hM' : IsEquivalentToAlgebra ι y (bimoduleAlgebra M')) :
    (∃ F : M.carrier ⥤ M'.carrier, F.IsEquivalence ∧ rexFunctors k M.carrier M'.carrier F) ∧
      (∃ F : C.carrier ⥤ C'.carrier, F.IsEquivalence ∧ rexFunctors k C.carrier C'.carrier F) ∧
        ∃ F : D.carrier ⥤ D'.carrier, F.IsEquivalence ∧ rexFunctors k D.carrier D'.carrier F := by
  obtain ⟨E⟩ := nonempty_equivalence_of_isEquivalentToAlgebra h.1 hM hM'
  have key (f : DeltaN.of.{w + 2} (fun _ : Fin 1 => ⦋1⦌) ⟶ DeltaN.of (fun _ : Fin 1 => ⦋1⦌)) :=
    Diagrams.valueEquivalence E (nerveEquiv.symm (op (Over.mk f)))
  obtain ⟨F, hF, hF', -⟩ := RexOp.exists_isEquivalence (key (𝟙 _))
  obtain ⟨G, hG, hG', -⟩ := RexOp.exists_isEquivalence (key fun _ => SimplexCategory.const _ _ 0)
  obtain ⟨H, hH, hH', -⟩ := RexOp.exists_isEquivalence (key fun _ => SimplexCategory.const _ _ 1)
  exact ⟨⟨F, hF, hF'⟩, ⟨G, hG, hG'⟩, H, hH, hH'⟩

variable (ι) in
/-- A map `F` to `Y` lands in the part on the finite tensor categories exactly when it sends every
object to the algebra of a finite tensor category and every 1-morphism to the bimodule of a finite
bimodule category, up to equivalence.  There is no condition on the higher morphisms. -/
theorem existsUnique_comp_inclusion_eq_iff
    {W : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)} (F : W ⟶ Y) :
    (∃! G : W ⟶ tensorPart ι, G ≫ tensorPart.inclusion ι = F) ↔
      (∀ x : ((W.obj (1 : ℕ)).obj (op (zeroIndex 3))) _⦋0⦌, ∃ C : FinTensorCat.{w, w, w + 1} k,
        IsEquivalentToAlgebra ι (((F.app (1 : ℕ)).app _).app _ x) (tensorAlgebra C)) ∧
      ∀ f : ((W.obj (1 : ℕ)).obj (op ((cellIndexFunctor 1 3).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌,
        ∃ (C D : FinTensorCat.{w, w, w + 1} k) (M : FinBimodCat k C D),
          IsEquivalentToAlgebra ι (((F.app (1 : ℕ)).app _).app _ f) (bimoduleAlgebra M) :=
  CellPartSanity.existsUnique_comp_inclusion_eq_iff Y _ _ F

variable (ι) in
/-- The objects of the part on the finite tensor categories are finite tensor categories. -/
theorem exists_isEquivalentToAlgebra (x : ((tensorPart ι).obj (1 : ℕ)).Obj) :
    ∃ C : FinTensorCat.{w, w, w + 1} k, IsEquivalentToAlgebra ι
      (NUpleSimplicialSpace.objMap ((tensorPart.inclusion ι).app (1 : ℕ)) x) (tensorAlgebra C) :=
  (CellPartSanity.inclusion_app _ _ _).1 x

variable (ι) in
/-- Every object of a completion `C` of the part on the finite tensor categories is equivalent to
the image of a finite tensor category. -/
theorem exists_isEquivalentObj {j : tensorPart ι ⋙ underlyingSegal (1 + 1 + 1) ⟶ C}
    (hj : ∀ m, IsCompletion (j.app m)) (c : (C.obj (1 : ℕ)).Obj) :
    ∃ (x : ((tensorPart ι ⋙ underlyingSegal (1 + 1 + 1)).obj (1 : ℕ)).Obj)
      (D : FinTensorCat.{w, w, w + 1} k),
      IsEquivalentToAlgebra ι (NUpleSimplicialSpace.objMap ((tensorPart.inclusion ι).app (1 : ℕ))
        (NUpleSimplicialSpace.objMap ((underlyingSegalCounit (1 + 1 + 1)).app
          ((tensorPart ι).obj (1 : ℕ))) x)) (tensorAlgebra D) ∧
        IsEquivalentObj (C.obj (1 : ℕ)) (NUpleSimplicialSpace.objMap (j.app (1 : ℕ)) x) c := by
  obtain ⟨x, hx⟩ := (hj (1 : ℕ)).exists_isEquivalentObj c
  obtain ⟨D, hD⟩ := exists_isEquivalentToAlgebra ι (NUpleSimplicialSpace.objMap
    ((underlyingSegalCounit (1 + 1 + 1)).app ((tensorPart ι).obj (1 : ℕ))) x)
  exact ⟨x, D, hD, hx⟩

/-! ### The algebras in `Rex_k` -/

section Points

/-- The monoidal infinity-category `Rex_k`, as a pullback of its first row. -/
theorem isPullback_firstRow : IsPullback (Limits.pullback.fst _ _ ≫ firstRow (RexOp.{w} k))
    (Limits.pullback.snd (rexBase k) (NDelta.cut 1)) ((rexProj k).app (op (zeroIndex 1)))
    (NDelta.cut 1) :=
  IsPullback.of_iso (.of_hasPullback (rexBase.{w} k) (NDelta.cut 1)) (Iso.refl _)
    (asIso (firstRow (RexOp.{w} k))) (Iso.refl _) (Iso.refl _) (by simp) (by simp)
    (Category.comp_id _) (by simp)

variable (h : IsAlgStrongRex k ι i)

include h

open StrongArrows (family chainMap strongArrows IsCompositeAt) in
/-- The points of `Y⟨m⟩` at the multi-index `(a, j, l)` are the algebras of shape `[a]`, in the
`m`-th power, in the category of strong arrows of shape `(j, l)` of `Rex_k`: the functors to `Rex_k`
from a string of `j` composable 1-morphisms, each with a chain of `l` composable 2-morphisms.  Their
relative tensor products are formed at every object of the string. -/
theorem bijOn_strongArrows (m : SegalGamma) (K : Fin (1 + 1 + 1) → SimplexCategory) :
    Set.BijOn (fun y => family (chainMap (((ι.app m).app (op K)).app _ y))) Set.univ
      {F | ∃ M, M ≫ (strongArrows (rexProj k) _ _).ι = F ∧ ∀ v, IsCompositeAt (rexProj k) F v} :=
  StrongArrows.bijOn_family h.1 m K

/-- The points of `Y⟨1⟩` are algebras in the monoidal infinity-category `Rex_k`. -/
theorem exists_eq_firstAlgebra (y : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    ∃ a : RexAlgebra.{w} k _,
      a.toHom = firstAlgebra (((ι.app (1 : ℕ)).app (op K)).app _ y) ≫ firstNerve _ _ := by
  obtain ⟨A, hA, e⟩ := TCPresentation.exists_eq_firstAlgebra h.1
    (RexOp.isSymmetricMonoidal_rowsProj k _) isPullback_firstRow y
  exact ⟨⟨_, A, rfl, hA⟩, congrArg (· ≫ firstNerve _ _) e⟩

variable (hg : ∀ (D : SSet.{w + 2}) (r : D ⟶ NDelta.{w + 2} 1),
  IsDeltaOfSymmetric ((rexProj k).app (op (zeroIndex 1))) r → HasGoodRelativeTensorProducts r)

include hg

/-- Let the monoidal infinity-category underlying `Rex_k` have good relative tensor products.  Then
every algebra in `Rex_k` is an object of `Y⟨1⟩`, and every bimodule in `Rex_k` is a 1-morphism. -/
theorem exists_point (hK : (K 0).len ≤ 1) {J : Fin 1 → SimplexCategory}
    (hJ : (initFunctor 1).obj ((takeFunctor (1 + 1) 1).obj K) = J) (a : RexAlgebra.{w} k J) :
    ∃ y : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌, IsEquivalentToAlgebra ι y a := by
  subst hJ
  obtain ⟨A, e, hA⟩ := a.2
  obtain ⟨y, hy⟩ := exists_firstAlgebra_eq_of_isDeltaAlg h.1
    (RexOp.isSymmetricMonoidal_rowsProj k _) isPullback_firstRow hg hK hA
  refine ⟨y, y, Iso.refl _, rfl, (congrArg (· ≫ firstNerve _ _) hy).trans (e.trans ?_)⟩
  exact ((congrArg (· ≫ a.toHom) ((NDelta.overFunctor 1).map_id _)).trans (Category.id_comp _)).symm

/-- Let `Rex_k` have good relative tensor products.  Then every finite tensor category is an object
of `Y⟨1⟩`, and every finite bimodule category is a 1-morphism. -/
theorem exists_isEquivalentToAlgebra_and_exists {C D : FinTensorCat.{w, w, w + 1} k}
    (M : FinBimodCat k C D) :
    (∃ y : ((Y.obj (1 : ℕ)).obj (op (zeroIndex 3))) _⦋0⦌,
        IsEquivalentToAlgebra ι y (tensorAlgebra C)) ∧
      ∃ f : ((Y.obj (1 : ℕ)).obj (op ((cellIndexFunctor 1 3).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌,
        IsEquivalentToAlgebra ι f (bimoduleAlgebra M) :=
  ⟨exists_point h hg (Nat.zero_le _) rfl _,
    exists_point h hg le_rfl (funext fun i => by fin_cases i; rfl) _⟩

open CommutativeAlgebra in
attribute [local instance] preadditiveCollageHom linearCollageHom preadditiveHom linearHom in
/-- Let `Rex_k` have good relative tensor products.  Then the modules over a commutative algebra
`A`, with their tensor product, are an object of `Y⟨1⟩`.  If it is a finite tensor category `C`,
then an equivalence of linear categories from `C` to the modules sends the unit object to `A`. -/
theorem exists_isEquivalentToAlgebra_modules (A : Type w) [CommRing A] [Algebra k A]
    [IsNoetherianRing A] :
    ∃ y : ((Y.obj (1 : ℕ)).obj (op (zeroIndex 3))) _⦋0⦌, IsEquivalentToAlgebra ι y (modules k A) ∧
      ∀ C : FinTensorCat.{w, w, w + 1} k, IsEquivalentToAlgebra ι y (tensorAlgebra C) →
        ∃ F : C.carrier ⥤ FGModuleCat.{w} A, F.IsEquivalence ∧
          rexFunctors k C.carrier (FGModuleCat.{w} A) F ∧
            Nonempty (F.obj (𝟙_ C.carrier) ≅ 𝟙_ (FGModuleCat.{w} A)) := by
  obtain ⟨y, hy⟩ := exists_point h hg (K := zeroIndex 3) (Nat.zero_le _) rfl (modules k A)
  exact ⟨y, hy, fun C hC => (nonempty_equivalence_of_isEquivalentToAlgebra h.1 hC hy).elim
    ((hasRightExactComposition_single C).exists_isEquivalence_unit
      (hasRightExactComposition_star k A))⟩

/-- Let `Rex_k` have good relative tensor products.  Then not every object of `Y⟨1⟩` is a finite
tensor category: the finite-dimensional vector spaces over the field of rational functions over `k`
are none. -/
theorem exists_not_isEquivalentToAlgebra :
    ∃ y : ((Y.obj (1 : ℕ)).obj (op (zeroIndex 3))) _⦋0⦌,
      IsEquivalentToAlgebra ι y (CommutativeAlgebra.modules k (RatFunc k)) ∧
        ∀ C : FinTensorCat.{w, w, w + 1} k, ¬ IsEquivalentToAlgebra ι y (tensorAlgebra C) := by
  obtain ⟨y, hy, key⟩ := exists_isEquivalentToAlgebra_modules h hg (RatFunc k)
  refine ⟨y, hy, fun C hC => CommutativeAlgebra.not_finite_ratFunc k ?_⟩
  obtain ⟨F, hF, ⟨h₁, h₂, -⟩, -⟩ := key C hC
  exact CommutativeAlgebra.finite_of_isEquivalence (C := C.carrier) F

/-- Let `Rex_k` have good relative tensor products.  Then over a field `k` that is not perfect there
is a finite field extension `K` such that the modules over `K ⊗ K`, the product of the finite tensor
category of vector spaces over `K` with itself, are an object of `Y⟨1⟩` but no finite tensor
category. -/
theorem exists_not_isEquivalentToAlgebra_of_not_perfectField (hk : ¬ PerfectField k) :
    ∃ (K : Type w) (_ : Field K) (_ : Algebra k K) (_ : Module.Finite k K)
      (_ : IsNoetherianRing (K ⊗[k] K)) (y : ((Y.obj (1 : ℕ)).obj (op (zeroIndex 3))) _⦋0⦌),
      IsEquivalentToAlgebra ι y (CommutativeAlgebra.modules k (K ⊗[k] K)) ∧
        ∀ C : FinTensorCat.{w, w, w + 1} k, ¬ IsEquivalentToAlgebra ι y (tensorAlgebra C) := by
  obtain ⟨K, _, _, _, -, hns⟩ :=
    FiniteModules.exists_isSemisimple_not_isSemisimple_tensorProduct k hk
  have : IsNoetherianRing (K ⊗[k] K) := IsNoetherianRing.of_finite k (K ⊗[k] K)
  obtain ⟨y, hy, key⟩ := exists_isEquivalentToAlgebra_modules h hg (K ⊗[k] K)
  refine ⟨K, _, _, inferInstance, this, y, hy, fun C hC => hns ?_⟩
  obtain ⟨F, _, -, ⟨e⟩⟩ := key C hC
  obtain ⟨_⟩ := C.rigid
  have h₁ : Projective (𝟙_ C.carrier) := (F.asEquivalence.map_projective_iff _).1
    (Projective.of_iso e.symm (projective_unit_fgModuleCat _))
  have := FiniteModules.isFiniteAbelian k (K ⊗[k] K)
  exact IsFiniteAbelian.isSemisimple_of_forall_projective k _ fun X =>
    (F.asEquivalence.symm.map_projective_iff X).1 (projective_of_projective_tensorUnit h₁ _)

end Points

/-! ### Uniqueness -/

/-- A map over the maps into the powers of the rows preserves equivalence to a given algebra. -/
theorem isEquivalentToAlgebra_map {e : Y ⟶ Y'} (he : e ≫ ι' = ι)
    {y : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌} {J : Fin 1 → SimplexCategory}
    {a : RexAlgebra.{w} k J} (h : IsEquivalentToAlgebra ι y a) :
    IsEquivalentToAlgebra ι' (((e.app (1 : ℕ)).app (op K)).app _ y) a := by
  obtain ⟨y', g, hy, ha⟩ := h
  subst he
  refine ⟨((e.app (1 : ℕ)).app (op K)).app _ y', g, ?_, ha⟩
  exact congrArg (SSet.mapπ₀ ((e.app (1 : ℕ)).app (op K))) hy

/-- A map over the maps into the powers of the rows sends the part on the finite tensor categories
to the one of its target. -/
theorem exists_tensorPart_hom {e : Y ⟶ Y'} (he : e ≫ ι' = ι) :
    ∃ E : tensorPart ι ⟶ tensorPart ι',
      E ≫ tensorPart.inclusion ι' = tensorPart.inclusion ι ≫ e := by
  refine ((existsUnique_comp_inclusion_eq_iff ι' (tensorPart.inclusion ι ≫ e)).2
    ⟨fun x => ?_, fun f => ?_⟩).exists
  · obtain ⟨C, h⟩ := (CellPartSanity.inclusion_app _ _ _).1 x
    exact ⟨C, isEquivalentToAlgebra_map he h⟩
  · obtain ⟨C, D, M, h⟩ := (CellPartSanity.inclusion_app _ _ _).2 f
    exact ⟨C, D, M, isEquivalentToAlgebra_map he h⟩

/-- The part on the finite tensor categories does not depend on the choice of the `Γ`-object of
composite algebras. -/
theorem exists_tensorPart_iso (e : Y ≅ Y') (he : e.hom ≫ ι' = ι) :
    ∃ E : tensorPart ι ≅ tensorPart ι',
      E.hom ≫ tensorPart.inclusion ι' = tensorPart.inclusion ι ≫ e.hom := by
  obtain ⟨E, hE⟩ := exists_tensorPart_hom he
  obtain ⟨E', hE'⟩ := exists_tensorPart_hom (e := e.inv) (ι := ι') (ι' := ι)
    ((Iso.inv_comp_eq e).2 he.symm)
  refine ⟨⟨E, E', ?_, ?_⟩, hE⟩
  · have : Mono (tensorPart.inclusion ι) := CellPartSanity.mono_inclusion _ _ _
    rw [← cancel_mono (tensorPart.inclusion ι), Category.assoc, hE', ← Category.assoc, hE]
    simp
  · have : Mono (tensorPart.inclusion ι') := CellPartSanity.mono_inclusion _ _ _
    rw [← cancel_mono (tensorPart.inclusion ι'), Category.assoc, hE, ← Category.assoc, hE']
    simp

/-- The symmetric monoidal 3-category `TC` is unique up to equivalence: two of them are completions
of the same part of the Morita category, up to levelwise weak homotopy equivalences. -/
theorem exists_span_of_isTC {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (h : IsTC k A)
    (h' : IsTC k A') :
    ∃ (W C C' : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} 3) (f : W ⟶ C) (f' : W ⟶ C')
      (a : A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w + 2, w} ⟶ C)
      (a' : A' ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w + 2, w} ⟶ C'),
      (∀ m, IsCompletion (f.app m) ∧ IsCompletion (f'.app m)) ∧
        ∀ m K, HigherCat.IsWeakEquivalence ((a.app m).app K) ∧
          HigherCat.IsWeakEquivalence ((a'.app m).app K) := by
  obtain ⟨-, Y, B, C, ι, i, j, f, a, hi, hj, -, ha⟩ := h
  obtain ⟨-, Y', B', C', ι', i', j', f', a', hi', hj', -, ha'⟩ := h'
  obtain ⟨e, he⟩ := exists_iso_of_range_eq ι ι' (fun k K => (hi.1 k K.unop).1)
    (fun k K => (hi'.1 k K.unop).1) fun k K => (hi.1 k K.unop).2.trans (hi'.1 k K.unop).2.symm
  obtain ⟨E, -⟩ := exists_tensorPart_iso e he
  exact ⟨_, C, C', j, Functor.whiskerRight E.hom (underlyingSegal 3) ≫ j', a, a', fun m =>
    ⟨hj m, (hj m).1, (hj' m).2.1,
      (hj' m).2.2.isIso_comp ((underlyingSegal 3).map (E.hom.app m))⟩, fun m K => ⟨ha m K, ha' m K⟩⟩

/-- The 3-category `TC` can be read in every model `Y` of the category of algebras in `Rex_k`: it is
the completion of the part of `Y` on the finite tensor categories, and each of its objects is
equivalent to a finite tensor category. -/
theorem exists_completion_of_isTC {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (h : IsTC k A)
    (hi : IsAlgStrongRex k ι i) :
    ∃ (C : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1))
      (j : tensorPart ι ⋙ underlyingSegal (1 + 1 + 1) ⟶ C)
      (a : A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w + 2, w} ⟶ C),
      (∀ m, IsCompletion (j.app m)) ∧ (∀ m K, HigherCat.IsWeakEquivalence ((a.app m).app K)) ∧
        ∀ c : (A.obj (1 : ℕ)).Obj,
          ∃ (x : ((tensorPart ι ⋙ underlyingSegal (1 + 1 + 1)).obj (1 : ℕ)).Obj)
            (D : FinTensorCat.{w, w, w + 1} k),
            IsEquivalentToAlgebra ι (NUpleSimplicialSpace.objMap
              ((tensorPart.inclusion ι).app (1 : ℕ)) (NUpleSimplicialSpace.objMap
                ((underlyingSegalCounit (1 + 1 + 1)).app ((tensorPart ι).obj (1 : ℕ))) x))
                  (tensorAlgebra D) ∧
            IsEquivalentObj (C.obj (1 : ℕ)) (NUpleSimplicialSpace.objMap (j.app (1 : ℕ)) x)
              ((a.app (1 : ℕ)).app _ |>.app _ ⟨c⟩) := by
  obtain ⟨-, Y', B', C, ι', i', j, f, a, hi', hj, -, ha⟩ := h
  obtain ⟨e, he⟩ := exists_iso_of_range_eq ι ι' (fun k K => (hi.1 k K.unop).1)
    (fun k K => (hi'.1 k K.unop).1) fun k K => (hi.1 k K.unop).2.trans (hi'.1 k K.unop).2.symm
  obtain ⟨E, -⟩ := exists_tensorPart_iso e he
  let E' := Functor.isoWhiskerRight E (underlyingSegal (1 + 1 + 1))
  have hj' (m) : IsCompletion ((E'.hom ≫ j).app m) :=
    (hj m).isIso_comp (E'.hom.app m) ((hj m).1.of_iso (E'.app m).symm)
  exact ⟨C, _, a, hj', ha, fun c => exists_isEquivalentObj ι hj' _⟩

/-- A functor with Kan complexes as its spaces that is levelwise equivalent to `TC` is `TC`. -/
theorem isTC_of_levelwise {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (h : IsTC k A)
    (g : A' ⟶ A) (hA' : ∀ m K, KanComplex ((A'.obj m).obj K))
    (hg : ∀ m K, HigherCat.IsWeakEquivalence ((g.app m).app K)) : IsTC k A' := by
  obtain ⟨-, Y, B, C, ι, i, j, f, a, hi, hj, hf, ha⟩ := h
  refine ⟨hA', Y, B, C, ι, i, j, f, Functor.whiskerRight g _ ≫ a, hi, hj, hf, fun m K => ?_⟩
  refine HigherCat.IsWeakEquivalence.comp ?_ (ha m K)
  exact (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
    ((SSet.Ulift.isWeakEquivalence_map_iff.{w + 2} _).2
      ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2 (hg m K)))

/-! ### Completeness -/

/-- The values of `TC`, lifted to the universe of the Morita category, are complete 3-fold Segal
spaces. -/
theorem isCompleteNFoldSegal_of_isTC {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (h : IsTC k A)
    (m : SegalGamma) :
    IsCompleteNFoldSegal
      (A.obj m ⋙ SSet.uliftFunctor.{w + 2} : NUpleSimplicialSpace.{w + 2} 3) := by
  obtain ⟨hA, _, _, C, _, _, j, _, a, -, hj, -, ha⟩ := h
  exact (isCompleteNFoldSegal_iff_of_levelwise (a.app m)
    (fun K => (SSet.Ulift.kanComplex_iff _).2 (hA m K)) (fun K => (hj m).2.1.2.1 K.unop) (ha m)).2
      (hj m).2.1

/-- The interval in the direction of the 2-morphisms, with discrete spaces, is not `TC`: it has
2-morphisms that do not lie between 1-morphisms. -/
theorem not_isTC_interval : ¬ IsTC k ((Functor.const _).obj
    ((Pi.eval (fun _ : Fin 3 => SimplexCategory) 1).op ⋙ (Δ[1] : SSet.{w}) ⋙
      HigherCat.discrete)) := by
  intro h
  have h₁ := (isCompleteNFoldSegal_of_isTC h (0 : ℕ)).1.2 0 (zeroIndex 3) fun _ => ⦋1⦌
  rw [← SSet.Ulift.isWeakEquivalence_iff_higherCat] at h₁
  have h₂ := (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
    ((SSet.Ulift.isWeakEquivalence_map_iff.{w + 2} _).1 h₁)
  obtain ⟨c, hc⟩ := ((isWeakEquivalence_discrete_map_iff _).1 h₂).2 (stdSimplex.objEquiv.symm (𝟙 _))
  have key (i : Fin 2) := congrArg (fun f => (ULift.down f).toOrderHom i) hc
  exact absurd ((key 0).symm.trans (key 1)) (by decide)

end ComparisonTheorems.TCPresentation.MoritaTCSanity
