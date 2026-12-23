/-
The change of objects along coverings in the second direction of a diagram of Segal spaces.
-/
import Canon.Lemmas.HigherCat.UnderlyingSegalCounit
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.Markings
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedMonoidal

/-!
# Marked levels

For a diagram `B` of (n+2)-uple simplicial spaces and coverings `p` of its levels `(a, 0, …, 0)`,
natural in `a` and in the diagram, the marked part of `B` has at every first index `a` the change
of objects of the (n+1)-uple space `B_(a, -)` along `p`. It is Segal when the coverings have one
marking over each object and split along spines, and symmetric monoidal when moreover they split
along the Segal maps.

## Main definitions and results

* `BraidedDualizability.FramedPart.markedPart`, `markedPartι`, `markedPartMarks`.
* `exists_markedObjects`: the levels `(a, 0, …, 0)` are the markings.
* `isNFoldSegal_markedPart`, `isSymmetricMonoidal_markedPart`,
  `isSymmetricMonoidal_markedPart_markings`.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat Limits MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace BraidedDualizability.FramedPart

/-- A covering of a Segal space that is bijective over objects and splits along spines is a
Segal space. -/
theorem isSegalSpace_of_isCovering {W Z : SimplicialObject SSet.{u}} (π : W ⟶ Z)
    (hZ : IsSegalSpace Z) (hπ : ∀ a, IsCovering (π.app a))
    (h₀ : Function.Bijective ((π.app (op ⦋0⦌)).app (op ⦋0⦌)))
    (hs : ∀ m k (z : (Z _⦋m + k⦌) _⦋0⦌) (x : (W _⦋m⦌) _⦋0⦌) (y : (W _⦋k⦌) _⦋0⦌),
      (π.app _).app _ x =
          (Z.map (SimplexCategory.subinterval (n := m + k) 0 m (by omega)).op).app _ z →
      (π.app _).app _ y =
          (Z.map (SimplexCategory.subinterval (n := m + k) m k le_rfl).op).app _ z →
      ∃! s, (π.app _).app _ s = z ∧
        (W.map (SimplexCategory.subinterval (n := m + k) 0 m (by omega)).op).app _ s = x ∧
        (W.map (SimplexCategory.subinterval (n := m + k) m k le_rfl).op).app _ s = y) :
    IsSegalSpace W := by
  have hK : ∀ a, SSet.KanComplex (W.obj a) := fun a =>
    have : SSet.KanComplex (Z.obj a) := hZ.1 a.unop.len
    (hπ a).kanComplex
  refine ⟨fun k => hK _, fun m k => ?_⟩
  have := (hπ (op ⦋0⦌)).isIso_of_bijective h₀
  have : ∀ a, SSet.KanComplex (Z.obj a) := fun a => hZ.1 a.unop.len
  have := hK
  let a := (SimplexCategory.subinterval (n := m + k) 0 m (by omega)).op
  let b := (SimplexCategory.subinterval (n := m + k) m k le_rfl).op
  let f := Z.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op
  let g := Z.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0).op
  have sq₂ := isPullback_hoPullback_map_fst_snd (π.app (op ⦋m⦌)) (π.app (op ⦋k⦌)) f g
  have := ((hπ (op ⦋m⦌)).tensorHom (hπ (op ⦋k⦌))).fibration
  have := fibration_of_isPullback sq₂
  have wW := map_subinterval_comp_map_const W m k
  have wZ := map_subinterval_comp_map_const Z m k
  have w' : W.map a ≫ π.app (op ⦋m⦌) ≫ f = W.map b ≫ π.app (op ⦋k⦌) ≫ g := by
    simp only [a, b, f, g, ← π.naturality, reassoc_of% wW]
  have sq₁ : IsPullback (hoPullback.lift w' ≫ lift (hoPullback.fst _ _) (hoPullback.snd _ _))
      (π.app _) (π.app (op ⦋m⦌) ⊗ₘ π.app (op ⦋k⦌))
      (hoPullback.lift wZ ≫ lift (hoPullback.fst f g) (hoPullback.snd f g)) := by
    rw [comp_lift, comp_lift, hoPullback.lift_fst, hoPullback.lift_snd, hoPullback.lift_fst,
      hoPullback.lift_snd]
    refine (hπ _).isPullback ((hπ _).tensorHom (hπ _))
      (by ext : 1 <;> simp [π.naturality, a, b]) fun z x hx => ?_
    obtain ⟨s, ⟨hs₁, hs₂, hs₃⟩, hu⟩ := hs m k z x.1 x.2 (congrArg Prod.fst hx)
      (congrArg Prod.snd hx)
    exact ⟨s, ⟨hs₁, Prod.ext hs₂ hs₃⟩, fun t ht =>
      hu t ⟨ht.1, congrArg Prod.fst ht.2, congrArg Prod.snd ht.2⟩⟩
  have sq := IsPullback.of_right sq₁ (by
    rw [hoPullback.lift_map, hoPullback.comp_lift]
    exact hoPullback.lift_congr _ (π.naturality a) (π.naturality b)) sq₂
  have : SSet.KanComplex (hoPullback (Z.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (Z.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0).op)) := kanComplex_hoPullback _ _
  have hL := isWeakEquivalence_of_isPullback sq (hZ.2 m k).isWeakEquivalence_lift
  have hM := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_id (W _⦋m⦌)) (isWeakEquivalence_id (W _⦋k⦌))
    (isWeakEquivalence_of_isIso (π.app (op ⦋0⦌)))
    (f := W.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
    (g := W.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0).op)
    (f' := π.app (op ⦋m⦌) ≫ f) (g' := π.app (op ⦋k⦌) ≫ g)
    (by simp [f]) (by simp [g])
  refine .of_isWeakEquivalence_lift wW (IsWeakEquivalence.of_comp_right hM ?_)
  rw [hoPullback.lift_map]
  refine (congrArg IsWeakEquivalence ?_).mp hL
  exact hoPullback.lift_congr _ (Category.comp_id _).symm (Category.comp_id _).symm

variable {n : ℕ} {J : Type w} [Category.{v} J] (B : J ⥤ NUpleSimplicialSpace.{u} (n + 2))

/-- The levels in the first direction of a diagram, as one diagram. -/
abbrev rows : J × SimplexCategoryᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1) :=
  Functor.uncurry.obj (B ⋙ splitFirst (n + 1))

/-- The levels `(a, 0, …, 0)` of a diagram, natural in `a`. -/
abbrev rowObjects : J × SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  rows B ⋙ objectSpace n

variable {M : J × SimplexCategoryᵒᵖ ⥤ SSet.{u}} (p : M ⟶ rowObjects B)

/-- The levels of the marked part, as simplicial objects in the first direction. -/
noncomputable def markedLevels : J ⥤ SimplicialObject (NUpleSimplicialSpace.{u} (n + 1)) :=
  Functor.curry.obj (repointed (rows B) p)

/-- The marked part: the change of objects of every level in the first direction. -/
noncomputable def markedPart : J ⥤ NUpleSimplicialSpace.{u} (n + 2) :=
  markedLevels B p ⋙ joinFirst (n + 1)

/-- The map forgetting markings and paths. -/
noncomputable def markedPartι : markedPart B p ⟶ B :=
  Functor.whiskerRight (Functor.curry.map (repointedι (rows B) p) ≫
      (Functor.currying.unitIso.app _).inv) (joinFirst (n + 1)) ≫
    Functor.whiskerLeft B (splitJoin (n + 1))

/-- The markings at the vertices. -/
noncomputable def markedPartMarks : markedPart B p ⟶
    Functor.curry.obj (((M ⋙ Functor.const _) ⋙ vertexPowers n) ⋙ joinFirst n) ⋙
      joinFirst (n + 1) :=
  Functor.whiskerRight (Functor.curry.map (repointedMarks (rows B) p)) (joinFirst (n + 1))

/-- The levels in the first direction at one value. -/
def rowsSectIso (j : J) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    (splitFirst (n + 1)).obj (B.obj j) ⋙ (evaluation _ _).obj K ≅
      Prod.sectR j SimplexCategoryᵒᵖ ⋙ rows B ⋙ (evaluation _ _).obj K :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {a b} φ => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    show (((splitFirst (n + 1)).obj (B.obj j)).map φ).app K =
      ((((B ⋙ splitFirst (n + 1)).map (𝟙 j)).app a) ≫
        ((splitFirst (n + 1)).obj (B.obj j)).map φ).app K
    simp)

variable {B p}

/-- The marked part of an (n+2)-fold Segal space is one, when the coverings have one marking over
each object and split along spines. -/
theorem isNFoldSegal_markedPart {j : J} (hB : IsNFoldSegal (B.obj j))
    (hp : ∀ x, IsCovering (p.app x))
    (h₀ : Function.Bijective ((p.app (j, op ⦋0⦌)).app (op ⦋0⦌)))
    (hs : ∀ m k (z : ((rowObjects B).obj (j, op ⦋m + k⦌)) _⦋0⦌) (x : (M.obj (j, op ⦋m⦌)) _⦋0⦌)
      (y : (M.obj (j, op ⦋k⦌)) _⦋0⦌),
      (p.app _).app _ x = ((rowObjects B).map (Prod.mkHom (𝟙 j)
        (SimplexCategory.subinterval (n := m + k) 0 m (by omega)).op)).app _ z →
      (p.app _).app _ y = ((rowObjects B).map (Prod.mkHom (𝟙 j)
        (SimplexCategory.subinterval (n := m + k) m k le_rfl).op)).app _ z →
      ∃! s, (p.app _).app _ s = z ∧
        (M.map (Prod.mkHom (𝟙 j)
          (SimplexCategory.subinterval (n := m + k) 0 m (by omega)).op)).app _ s = x ∧
        (M.map (Prod.mkHom (𝟙 j)
          (SimplexCategory.subinterval (n := m + k) m k le_rfl).op)).app _ s = y) :
    IsNFoldSegal ((markedPart B p).obj j) := by
  have hR : ∀ a, IsNFoldSegal ((rows B).obj (j, a)) := fun a => hB.curry_obj a.unop
  have kR : ∀ a K, SSet.KanComplex (((rows B).obj (j, a)).obj K) := fun a K =>
    (hR a).1.kanComplex_obj 0 K.unop
  have kM : ∀ a, SSet.KanComplex (M.obj (j, a)) := fun a =>
    have : SSet.KanComplex ((rowObjects B).obj (j, a)) := kR a _
    (hp (j, a)).kanComplex
  have hfirst : ∀ K, IsSegalSpace
      (Prod.sectR j SimplexCategoryᵒᵖ ⋙ rows B ⋙ (evaluation _ _).obj K) := fun K => by
    refine (?_ : IsSegalSpace _).of_iso (rowsSectIso B j K)
    have h := hB.1 0 ((consFunctor (n + 1)).obj (⦋0⦌, K.unop))
    rw [NUpleSimplicialSpace.slice, sliceFunctor_zero_eq] at h
    exact h
  refine ⟨fun i K => ?_, fun i K => ?_⟩
  · induction i using Fin.cases with
    | zero =>
      refine isSegalSpace_slice_zero_joinFirst ((markedLevels B p).obj j) K ?_
      refine isSegalSpace_comp_repointed (Prod.sectR j SimplexCategoryᵒᵖ) hfirst ?_ _
      exact isSegalSpace_of_isCovering (Functor.whiskerLeft (Prod.sectR j SimplexCategoryᵒᵖ) p)
        (hfirst _) (fun a => hp (j, a)) h₀ hs
    | succ i =>
      have := kM (op (K 0))
      exact isSegalSpace_slice_succ_joinFirst ((markedLevels B p).obj j) i K
        ((isNFoldSegal_repointed (A := rows B) (g := p) (hR (op (K 0)))).1 i _)
  · induction i using Fin.cases with
    | zero =>
      refine isEssentiallyConstant_freezeFunctor_zero_joinFirst ((markedLevels B p).obj j) K ?_
      have hc : IsEssentiallyConstant ((rows B).obj (j, op ⦋0⦌)) :=
        isEssentiallyConstant_splitFirst_obj_zero _ (hB.2 0 _)
      have := kM (op ⦋0⦌)
      refine isEssentiallyConstant_of_forall_isWeakEquivalence
        (fun K' => ((repointedι (rows B) p).app (j, op ⦋0⦌)).app K') (fun K' => ?_)
        (fun _ => ((repointedι (rows B) p).app (j, op ⦋0⦌)).naturality _) hc
      rw [repointedι_app_app]
      refine (isWeakEquivalence_fst_repointedLevels (A := rows B) (g := p) (kR _) _ _ ?_).comp ?_
      · have hiso : IsWeakEquivalence (p.app (j, op ⦋0⦌)) := by
          have : IsIso (p.app (j, op ⦋0⦌)) := (hp (j, op ⦋0⦌)).isIso_of_bijective h₀
          exact isWeakEquivalence_of_isIso _
        exact hiso.comp (hc.isWeakEquivalence_map_op
          ((consFunctor n).map (Prod.mkHom (𝟙 ⦋0⦌) (toZero fun i => K'.unop i.succ))))
      · exact @isWeakEquivalence_of_isIso _ _ _ (@Functor.map_isIso _ _ _ _ _ _ _ _
          (@isIso_op _ _ _ _ _ (isIso_relabelFirst n K'.unop)))
    | succ i =>
      have := kM (op (K 0))
      exact isEssentiallyConstant_freezeFunctor_succ_joinFirst ((markedLevels B p).obj j) i K
        ((isNFoldSegal_repointed (A := rows B) (g := p) (hR (op (K 0)))).2 i _)

/-- The levels `(a, 0, …, 0)` of the marked part are equivalent to the markings: every marked
point is a point of the marked part over its image, with itself as marking. -/
theorem exists_markedObjects (j : J) (a : SimplexCategoryᵒᵖ) :
    ∃ w : M.obj (j, a) ⟶
        (((markedLevels B p).obj j).obj a).obj (op ((consFunctor n).obj (⦋0⦌, zeroIndex n))),
      IsWeakEquivalence w ∧ w ≫ ((repointedι (rows B) p).app (j, a)).app _ = p.app (j, a) ∧
        w ≫ ((repointedMarks (rows B) p).app (j, a)).app _ =
          vertexPower.lift (op ⦋0⦌) fun _ => 𝟙 (M.obj (j, a)) :=
  exists_objects (j, a)

section Monoidal

variable {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {M : SegalGamma × SimplexCategoryᵒᵖ ⥤ SSet.{u}} {p : M ⟶ rowObjects B}

/-- The marked part of a symmetric monoidal Segal space is one, when the coverings have one
marking over each object and split along spines and along the Segal maps. -/
theorem isSymmetricMonoidal_markedPart (hB : IsSymmetricMonoidal B)
    (hp : ∀ x, IsCovering (p.app x))
    (h₀ : ∀ j : SegalGamma, Function.Bijective ((p.app (j, op ⦋0⦌)).app (op ⦋0⦌)))
    (hs : ∀ (j : SegalGamma) m k (z : ((rowObjects B).obj (j, op ⦋m + k⦌)) _⦋0⦌)
      (x : (M.obj (j, op ⦋m⦌)) _⦋0⦌) (y : (M.obj (j, op ⦋k⦌)) _⦋0⦌),
      (p.app _).app _ x = ((rowObjects B).map (Prod.mkHom (𝟙 j)
        (SimplexCategory.subinterval (n := m + k) 0 m (by omega)).op)).app _ z →
      (p.app _).app _ y = ((rowObjects B).map (Prod.mkHom (𝟙 j)
        (SimplexCategory.subinterval (n := m + k) m k le_rfl).op)).app _ z →
      ∃! s, (p.app _).app _ s = z ∧
        (M.map (Prod.mkHom (𝟙 j)
          (SimplexCategory.subinterval (n := m + k) 0 m (by omega)).op)).app _ s = x ∧
        (M.map (Prod.mkHom (𝟙 j)
          (SimplexCategory.subinterval (n := m + k) m k le_rfl).op)).app _ s = y)
    (hΓ : ∀ (m : ℕ) (a : SimplexCategoryᵒᵖ) (z : ((rowObjects B).obj ((m : SegalGamma), a)) _⦋0⦌)
      (x : Fin m → (M.obj (((1 : ℕ) : SegalGamma), a)) _⦋0⦌),
      (∀ β, (p.app _).app _ (x β) = ((rowObjects B).map
        (Prod.mkHom (SegalGamma.segalMorphism m β) (𝟙 a))).app _ z) →
      ∃! s, (p.app _).app _ s = z ∧ ∀ β,
        (M.map (Prod.mkHom (SegalGamma.segalMorphism m β) (𝟙 a))).app _ s = x β) :
    IsSymmetricMonoidal (markedPart B p) := by
  refine ⟨fun j => isNFoldSegal_markedPart (hB.1 j) hp (h₀ j) (hs j), fun m K => ?_⟩
  let a : SimplexCategoryᵒᵖ := op (K.unop 0)
  let f := fun β : Fin m => Prod.mkHom (SegalGamma.segalMorphism m β) (𝟙 a)
  have kR : ∀ (j : SegalGamma × SimplexCategoryᵒᵖ) K,
      SSet.KanComplex (((rows B).obj j).obj K) := fun j K =>
    (hB.1 j.1).1.kanComplex_obj 0 ((consFunctor (n + 1)).obj (j.2.unop, K.unop))
  have kZ : ∀ j, SSet.KanComplex ((rowObjects B).obj j) := fun j => kR j _
  have kM : ∀ j, SSet.KanComplex (M.obj j) := fun j => have := kZ j; (hp j).kanComplex
  have hrow : ∀ K', IsWeakEquivalence (Pi.lift fun β => ((rows B).map (f β)).app K') := fun K' => by
    simp only [f, rows, Functor.uncurry_obj_map, CategoryTheory.Functor.map_id, Category.comp_id]
    exact hB.2 m (op ((consFunctor (n + 1)).obj (a.unop, K'.unop)))
  refine (congrArg IsWeakEquivalence ?_).mp (isWeakEquivalence_pi_lift_repointed_map
    (A := rows B) (g := p) f kR kM hrow ?_ (op fun i => K.unop i.succ))
  · rfl
  · have hP := IsCovering.pi fun β : Fin m => hp (((1 : ℕ) : SegalGamma), a)
    have := hP.fibration
    have := kanComplex_pi fun _ : Fin m => (rowObjects B).obj (((1 : ℕ) : SegalGamma), a)
    have := kZ ((m : SegalGamma), a)
    refine isWeakEquivalence_of_isPullback
      ((hp ((m : SegalGamma), a)).isPullback hP (f := Pi.lift fun β => (rowObjects B).map (f β))
        (Limits.Pi.hom_ext _ _ fun β => by simp [f]) fun z x hx => ?_)
      (hrow (op ((consFunctor n).obj (⦋0⦌, zeroIndex n))))
    have hπ : ∀ β t, (Pi.π (fun _ => (rowObjects B).obj (((1 : ℕ) : SegalGamma), a)) β).app _
        ((Pi.lift fun β => (rowObjects B).map (f β)).app (op ⦋0⦌) t) =
          ((rowObjects B).map (f β)).app _ t := fun β t =>
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (Pi.lift_π (fun β => (rowObjects B).map (f β)) β) _) t
    have hπ' : ∀ β t, (Pi.π (fun _ => M.obj (((1 : ℕ) : SegalGamma), a)) β).app (op ⦋0⦌)
        ((Pi.lift fun β => M.map (f β)).app (op ⦋0⦌) t) = (M.map (f β)).app _ t := fun β t =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (Pi.lift_π (fun β => M.map (f β)) β) _) t
    obtain ⟨s, ⟨hs₁, hs₂⟩, hu⟩ := hΓ m a z (fun β =>
        (Pi.π (fun _ : Fin m => M.obj (((1 : ℕ) : SegalGamma), a)) β).app _ x) fun β => by
      rw [← hπ β z, ← hx]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (Limits.Pi.map_π (fun _ : Fin m => p.app (((1 : ℕ) : SegalGamma), a)) β) _) x).symm
    exact ⟨s, ⟨hs₁, pi_ext fun β => (hπ' β s).trans (hs₂ β)⟩, fun t ht => hu t ⟨ht.1, fun β =>
      (hπ' β t).symm.trans (congrArg _ ht.2)⟩⟩

/-- The marked part by markings is symmetric monoidal when markings are transported by operators,
unique over objects, and pairs along spines and tuples along the Segal maps. -/
theorem isSymmetricMonoidal_markedPart_markings (hB : IsSymmetricMonoidal B)
    {F : (simplices (rowObjects B)).Elements ⥤ Type u} (hF : IsTransported F)
    (h₀ : ∀ (j : SegalGamma) z,
      Nonempty (Unique (Marks (rowObjects B) F ((j, op ⦋0⦌), op ⦋0⦌) z)))
    (hs : ∀ (j : SegalGamma) (m k : ℕ) z,
      Function.Bijective fun u : Marks (rowObjects B) F ((j, op ⦋m + k⦌), op ⦋0⦌) z =>
        (moveMark F (Prod.mkHom (Prod.mkHom (𝟙 j)
            (SimplexCategory.subinterval (n := m + k) 0 m (by omega)).op) (𝟙 (op ⦋0⦌))) rfl u,
          moveMark F (Prod.mkHom (Prod.mkHom (𝟙 j)
            (SimplexCategory.subinterval (n := m + k) m k le_rfl).op) (𝟙 (op ⦋0⦌))) rfl u))
    (hΓ : ∀ (m : ℕ) (a : SimplexCategoryᵒᵖ) z,
      Function.Bijective fun (u : Marks (rowObjects B) F (((m : SegalGamma), a), op ⦋0⦌) z) β =>
        moveMark F (Prod.mkHom (Prod.mkHom (SegalGamma.segalMorphism m β) (𝟙 a))
          (𝟙 (op ⦋0⦌))) rfl u) :
    IsSymmetricMonoidal (markedPart B (markingsProj F)) := by
  refine isSymmetricMonoidal_markedPart hB (isCovering_markingsProj hF)
    (fun j => ⟨?_, fun z => ?_⟩)
    (fun j m k z x y hx hy => ?_)
    (fun m a z x hx => existsUnique_markings _ (hΓ m a) z x hx)
  · rintro ⟨z, u⟩ ⟨z', u'⟩ (e : z = z')
    subst e
    obtain ⟨hu⟩ := h₀ j z
    exact congrArg (Sigma.mk z) (hu.uniq u |>.trans (hu.uniq u').symm)
  · obtain ⟨hu⟩ := h₀ j z
    exact ⟨⟨z, hu.default⟩, rfl⟩
  · let tgt := fun b : Bool => ((j, op (cond b ⦋m⦌ ⦋k⦌)) : SegalGamma × SimplexCategoryᵒᵖ)
    let f : ∀ b, ((j, op ⦋m + k⦌) : SegalGamma × SimplexCategoryᵒᵖ) ⟶ tgt b := fun b =>
      match b with
      | true => Prod.mkHom (𝟙 j) (SimplexCategory.subinterval (n := m + k) 0 m (by omega)).op
      | false => Prod.mkHom (𝟙 j) (SimplexCategory.subinterval (n := m + k) m k le_rfl).op
    obtain ⟨s, ⟨h₁, h₂⟩, hu⟩ := existsUnique_markings f (F := F) (fun w =>
      ⟨fun u v e => (hs j m k w).1 (Prod.ext (congrFun e true) (congrFun e false)), fun t => by
        obtain ⟨u, e⟩ := (hs j m k w).2 (t true, t false)
        exact ⟨u, funext fun b => match b with
          | true => congrArg Prod.fst e
          | false => congrArg Prod.snd e⟩⟩) z (fun b => match b with
          | true => x
          | false => y) (fun b => match b with
          | true => hx
          | false => hy)
    exact ⟨s, ⟨h₁, h₂ true, h₂ false⟩, fun t ht => hu t ⟨ht.1, fun b => match b with
      | true => ht.2.1
      | false => ht.2.2⟩⟩

end Monoidal

end BraidedDualizability.FramedPart
