/-
Tests for `Canon.PrTensor.Presentation.MoritaPr`.
-/
import Canon.HigherCat.DwyerKan.Sanity
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.NaturalFamily
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.KanReplacementFunctor
import Canon.Lemmas.HigherCat.MoritaRows
import Canon.Lemmas.HigherCat.RowsAmbient
import Canon.Lemmas.SSet.UliftWeakEquivalence
import Canon.PrTensor.Presentation.MoritaPr
import Canon.TensorCat.TC.Presentation.ChainRows.Sanity

/-!
# Tests for `IsMoritaPr`

* In the rows of `Pr`, a chain of 2-cells lies over the map of indices of its 1-cells.
* Levelwise equivalence is reflexive and symmetric.  Constant functors at two sets are equivalent
  exactly if there is a bijection between the sets, and a functor that is equivalent to a symmetric
  monoidal complete fold Segal space is one.
* The values of a Morita category of algebras in `Pr` are complete fold Segal spaces, it is
  determined up to levelwise equivalence, and not every functor is one.  If the rows of `Pr` present
  a symmetric monoidal `(∞, 2)`-category `S`, it is an even higher Morita category of `S`.
-/

namespace PrTensor.MoritaPrSanity

universe v v' u

open CategoryTheory HigherCat Simplicial Opposite
open Published2.DuskinNerve ComparisonTheorems.TCPresentation

/-! ### The 2-category `Pr` by its rows -/

/-- A chain of 2-cells of `Pr` lies over the map of indices of its 1-cells. -/
theorem prRows_one {k : Type u} [Field k] {X Y : PrOp2.{u} k} {l : SimplexCategory}
    (F : Fin (l.len + 1) ⥤ (X ⟶ Y)) (p : Fin (l.len + 1)) :
    ((prRows k).app (op fun _ => l)).app (op ⦋1⦌)
        (SimplexData.one (B := Chains (PrOp2.{u} k) l) (X := ![X, Y]) F).toDiagram =
      ComposableArrows.mk₁ (F.obj p).index :=
  ChainRowsSanity.rowsProj_chainEdge (PrOp2.proj k) F p

/-! ### Levelwise equivalence -/

section LevelwiseEquivalent

variable {n : ℕ}

/-- Levelwise equivalence is reflexive and symmetric. -/
theorem isLevelwiseEquivalent_refl_symm (A : SegalGamma ⥤ NUpleSimplicialSpace.{v} n)
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{v'} n) :
    IsLevelwiseEquivalent A A ∧ (IsLevelwiseEquivalent A B → IsLevelwiseEquivalent B A) :=
  ⟨⟨_, 𝟙 _, 𝟙 _, fun _ _ => ⟨isWeakEquivalence_id _, isWeakEquivalence_id _⟩⟩,
    fun ⟨C, a, b, h⟩ => ⟨C, b, a, fun m K => ⟨(h m K).2, (h m K).1⟩⟩⟩

/-- The constant functors at two sets are levelwise equivalent exactly if there is a bijection
between the sets. -/
theorem isLevelwiseEquivalent_const_discrete_iff {S : Type v} {T : Type v'} :
    IsLevelwiseEquivalent
        ((Functor.const _).obj (NUpleSimplicialSpace.const n (HigherCat.discrete.obj S)))
        ((Functor.const _).obj (NUpleSimplicialSpace.const n (HigherCat.discrete.obj T))) ↔
      Nonempty (S ≃ T) := by
  constructor
  · rintro ⟨C, a, b, h⟩
    have h' := h (0 : ℕ) (op (zeroIndex n))
    let e := Equiv.ofBijective _ h'.1.bijective_mapπ₀
    let e' := Equiv.ofBijective _ h'.2.bijective_mapπ₀
    exact ⟨Equiv.ulift.symm.trans ((π₀DiscreteEquiv (ULift S)).symm.trans
      ((e.trans e'.symm).trans ((π₀DiscreteEquiv (ULift T)).trans Equiv.ulift)))⟩
  · rintro ⟨e⟩
    let f : SSet.uliftFunctor.{v', v}.obj (HigherCat.discrete.obj S) ≅
        SSet.uliftFunctor.{v, v'}.obj (HigherCat.discrete.obj T) :=
      NatIso.ofComponents (fun _ => (Equiv.ulift.trans (e.trans Equiv.ulift.symm)).toIso)
        fun _ => rfl
    exact ⟨(Functor.const _).obj (NUpleSimplicialSpace.const n _), { app _ := { app _ := f.hom } },
      { app _ := { app _ := 𝟙 _ } },
      fun _ _ => ⟨isWeakEquivalence_of_isIso f.hom, isWeakEquivalence_id _⟩⟩

/-- If two functors are levelwise equivalent, a map of multi-indices gives a weak equivalence in one
exactly if it gives one in the other. -/
theorem isWeakEquivalence_map_iff {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} n}
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{v'} n} (h : IsLevelwiseEquivalent A B) (m : SegalGamma)
    {K K' : (Fin n → SimplexCategory)ᵒᵖ} (f : K ⟶ K') :
    IsWeakEquivalence ((A.obj m).map f) ↔ IsWeakEquivalence ((B.obj m).map f) := by
  obtain ⟨C, a, b, h⟩ := h
  have key {X Y X' Y' : SSet.{max v v'}} {p : X ⟶ Y} {q : X' ⟶ Y'} {x : X ⟶ X'} {y : Y ⟶ Y'}
      (e : p ≫ y = x ≫ q) (hx : IsWeakEquivalence x) (hy : IsWeakEquivalence y) :
      IsWeakEquivalence p ↔ IsWeakEquivalence q :=
    ⟨fun hp => .of_comp_left hx (e ▸ hp.comp hy), fun hq => .of_comp_right hy (e ▸ hx.comp hq)⟩
  have lift {X Y : SSet.{v}} (p : X ⟶ Y) :
      IsWeakEquivalence (SSet.uliftFunctor.{v'}.map p) ↔ IsWeakEquivalence p := by
    rw [← SSet.Ulift.isWeakEquivalence_iff_higherCat, SSet.Ulift.isWeakEquivalence_map_iff,
      SSet.Ulift.isWeakEquivalence_iff_higherCat]
  have lift' {X Y : SSet.{v'}} (p : X ⟶ Y) :
      IsWeakEquivalence (SSet.uliftFunctor.{v}.map p) ↔ IsWeakEquivalence p := by
    rw [← SSet.Ulift.isWeakEquivalence_iff_higherCat, SSet.Ulift.isWeakEquivalence_map_iff,
      SSet.Ulift.isWeakEquivalence_iff_higherCat]
  rw [← lift, ← lift']
  exact (key ((a.app m).naturality f) (h m K).1 (h m K').1).trans
    (key ((b.app m).naturality f) (h m K).2 (h m K').2).symm

/-- Functors of the same universe that are levelwise equivalent are joined to a functor with Kan
complexes as its spaces. -/
theorem exists_kanComplex_of_isLevelwiseEquivalent {A B : SegalGamma ⥤ NUpleSimplicialSpace.{v} n}
    (h : IsLevelwiseEquivalent A B) :
    ∃ (C : SegalGamma ⥤ NUpleSimplicialSpace.{v} n) (a : A ⟶ C) (b : B ⟶ C),
      (∀ m K, SSet.KanComplex ((C.obj m).obj K)) ∧
        ∀ m K, IsWeakEquivalence ((a.app m).app K) ∧ IsWeakEquivalence ((b.app m).app K) := by
  obtain ⟨C, a, b, h⟩ := h
  obtain ⟨R, η, hR, hη⟩ := exists_functor_isWeakEquivalence_kanComplex.{v}
  let u (X : SSet.{v}) : X ≅ SSet.uliftFunctor.{v, v}.obj X :=
    NatIso.ofComponents (fun _ => Equiv.ulift.symm.toIso) fun _ => rfl
  let j (D : SegalGamma ⥤ NUpleSimplicialSpace.{v} n) :
      D ⟶ D ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v, v} :=
    { app m := { app K := (u ((D.obj m).obj K)).hom } }
  let c : C ⟶ C ⋙ (Functor.whiskeringRight _ _ _).obj R :=
    { app m := { app K := η.app _
                 naturality _ _ f := η.naturality _ }
      naturality _ _ f := by
        ext K : 2
        exact η.naturality _ }
  exact ⟨_, j A ≫ a ≫ c, j B ≫ b ≫ c, fun m K => hR _, fun m K =>
    ⟨(isWeakEquivalence_of_isIso (u _).hom).comp ((h m K).1.comp (hη _)),
      (isWeakEquivalence_of_isIso (u _).hom).comp ((h m K).2.comp (hη _))⟩⟩

/-- A functor with Kan complexes as its spaces that is levelwise equivalent to a symmetric monoidal
complete fold Segal space is one. -/
theorem isSymmetricMonoidalComplete_of_isLevelwiseEquivalent
    {A B : SegalGamma ⥤ NUpleSimplicialSpace.{v} n} (h : IsLevelwiseEquivalent A B)
    (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K)) (hB : IsSymmetricMonoidalComplete B) :
    IsSymmetricMonoidalComplete A := by
  obtain ⟨C, a, b, kC, h⟩ := exists_kanComplex_of_isLevelwiseEquivalent h
  have kB (m K) : SSet.KanComplex ((B.obj m).obj K) := (hB.2 m).2.1 K.unop
  open FurtherTheory.FusionLoops.HigherCat in
  exact ⟨(isSymmetricMonoidal_iff_of_levelwise a kA kC fun m K => (h m K).1).2
    ((isSymmetricMonoidal_iff_of_levelwise b kB kC fun m K => (h m K).2).1 hB.1), fun m =>
      (isCompleteNFoldSegal_iff_of_levelwise (a.app m) (kA m) (kC m) fun K => (h m K).1).2
        ((isCompleteNFoldSegal_iff_of_levelwise (b.app m) (kB m) (kC m) fun K => (h m K).2).1
          (hB.2 m))⟩

end LevelwiseEquivalent

/-! ### The Morita category -/

section Morita

variable {k : Type u} [Field k] {n : ℕ}

/-- The values of a Morita category of algebras in `Pr` are complete fold Segal spaces. -/
theorem isCompleteNFoldSegal_of_isMoritaPr
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 2} (n + 1 + 1)} (h : IsMoritaPr k n A)
    (m : SegalGamma) : IsCompleteNFoldSegal (A.obj m) := by
  obtain ⟨kA, B, hB, hAB⟩ := h
  obtain ⟨C, a, b, kC, h⟩ := exists_kanComplex_of_isLevelwiseEquivalent hAB
  have hm := hB.isCompleteNFoldSegal_obj m
  open FurtherTheory.FusionLoops.HigherCat in
  exact (isCompleteNFoldSegal_iff_of_levelwise (a.app m) (kA m) (kC m) fun K => (h m K).1).2
    ((isCompleteNFoldSegal_iff_of_levelwise (b.app m) (fun K => hm.2.1 K.unop) (kC m)
      fun K => (h m K).2).1 hm)

/-- The interval in the direction of the 2-morphisms, with discrete spaces, is no Morita category of
algebras in `Pr`: it has 2-morphisms that do not lie between 1-morphisms. -/
theorem not_isMoritaPr_interval : ¬ IsMoritaPr k n ((Functor.const _).obj
    ((Pi.eval (fun _ : Fin (n + 1 + 1) => SimplexCategory) 1).op ⋙ (Δ[1] : SSet.{v}) ⋙
      HigherCat.discrete)) := by
  rintro ⟨-, B, hB, h⟩
  have h₁ := (isWeakEquivalence_map_iff h (0 : ℕ) _).2
    ((hB.isCompleteNFoldSegal_obj (0 : ℕ)).1.2 0 (zeroIndex (n + 1 + 1)) fun _ => ⦋1⦌)
  obtain ⟨c, hc⟩ := ((isWeakEquivalence_discrete_map_iff _).1 h₁).2
    (SSet.stdSimplex.objEquiv.symm (𝟙 _))
  have key (i : Fin 2) := congrArg (fun f => (ULift.down f).toOrderHom i) hc
  exact zero_ne_one (α := Fin 2) ((key 0).symm.trans (key 1))

/-- A functor with Kan complexes as its spaces and a natural map to a Morita category of algebras in
`Pr` that is a weak equivalence at every level is one. -/
theorem isMoritaPr_of_levelwise {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 1 + 1)}
    (h : IsMoritaPr k n A) (g : A' ⟶ A) (kA' : ∀ m K, SSet.KanComplex ((A'.obj m).obj K))
    (hg : ∀ m K, IsWeakEquivalence ((g.app m).app K)) : IsMoritaPr k n A' := by
  obtain ⟨-, B, hB, C, a, b, h⟩ := h
  refine ⟨kA', B, hB, C, Functor.whiskerRight g _ ≫ a, b, fun m K => ⟨?_, (h m K).2⟩⟩
  exact ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
    ((SSet.Ulift.isWeakEquivalence_map_iff.{u + 2} _).2
      ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2 (hg m K)))).comp (h m K).1

/-- The Morita category of algebras in `Pr` is unique: two of them are levelwise equivalent to
completions of the same fold Segal spaces. -/
theorem exists_completions_of_isMoritaPr
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 1 + 1)}
    {A' : SegalGamma ⥤ NUpleSimplicialSpace.{v'} (n + 1 + 1)} (h : IsMoritaPr k n A)
    (h' : IsMoritaPr k n A') :
    ∃ (W B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u + 2} (n + 1 + 1)) (f : W ⟶ B) (f' : W ⟶ B'),
      (∀ m, IsCompletion (f.app m) ∧ IsCompletion (f'.app m)) ∧
        IsLevelwiseEquivalent A B ∧ IsLevelwiseEquivalent A' B' := by
  obtain ⟨-, B, ⟨-, Y, i, ⟨ι, hι⟩, hi⟩, hAB⟩ := h
  obtain ⟨-, B', ⟨-, Y', i', ⟨ι', hι'⟩, hi'⟩, hAB'⟩ := h'
  obtain ⟨e, -⟩ := exists_iso_of_range_eq ι ι' (fun k K => (hι k K.unop).1)
    (fun k K => (hι' k K.unop).1) fun k K => (hι k K.unop).2.trans (hι' k K.unop).2.symm
  exact ⟨_, B, B', i, Functor.whiskerRight e.hom (underlyingSegal _) ≫ i', fun m =>
    ⟨hi m, (hi' m).isIso_comp ((underlyingSegal _).map (e.hom.app m)) (hi m).1⟩, hAB, hAB'⟩

/-- If the rows of `Pr` present a symmetric monoidal `(∞, 2)`-category `S`, a Morita category of
algebras in `Pr` is levelwise equivalent to an even higher Morita category of `S`. -/
theorem exists_isEvenHigherMoritaGamma {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 1 + 1)}
    (h : IsMoritaPr k n A) {S : SegalGamma ⥤ NUpleSimplicialSpace.{u + 2} (1 + 1)}
    (hS : IsRowPresentation (prRows k) S) : ∃ B, IsEvenHigherMoritaGamma S n B ∧
      IsLevelwiseEquivalent A B :=
  have ⟨_, B, hB, hAB⟩ := h
  ⟨B, ⟨_, prRows k, hS, hB⟩, hAB⟩

end Morita

end PrTensor.MoritaPrSanity
