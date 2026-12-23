import Canon.Bordism.Higher.Framed
import Canon.Lemmas.HigherCat.UnderlyingEmInsert
import Canon.Lemmas.Tangle.Higher.BordStabilisation
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# The framed cobordism category as a colimit of looped tangle categories

For `m ≥ 0` the framed `n`-dimensional tangles of codimension `k + m`, looped `m` times, form an
`E_k`-monoidal `(∞, n)`-category, delooped as an `(k + n)`-uple simplicial space.  Stabilisation
maps each to the next.  The colimits over `m`, one for each `k`, are loops of one another: together
they are one symmetric monoidal `(∞, n)`-category, that of framed cobordisms.

## Main definitions

* `HigherTangle.insertOnes n k m`: the multi-indices of the `m`-fold loops.
* `HigherTangle.loopedSequence n k`: the sequence of the looped tangle categories.
* `HigherTangle.colimitLoopIso n k`: the colimit for `k` is the loops of the colimit for `k + 1`.
* `HigherTangle.framedCobordisms n`: the framed cobordism category.
-/

open CategoryTheory Simplicial Opposite Limits

namespace HigherTangle

open HigherBord HigherCat

variable (n k : ℕ)

/-- The multi-index of length `k + m + n` got from one of length `k + n` by putting `m` entries
`⦋1⦌` after the first `k`: restriction along it takes `m`-fold loops. -/
def insertOnes : (m : ℕ) → (Fin (k + n) → SimplexCategory) ⥤ (Fin (k + m + n) → SimplexCategory)
  | 0 => 𝟭 _
  | m + 1 => insertOnes m ⋙ insertIndex (k + m) n

/-- The loops of `HigherTangle.framedCobordisms`: the `m`-fold loops of the framed tangles of
codimension `k + m`, delooped `k` times. -/
noncomputable abbrev loopedTangles (m : ℕ) : NUpleSimplicialSpace.{0} (k + n) :=
  (insertOnes n k m).op ⋙ Tang 0 (k + m) n

/-- Stabilisation from the `m`-fold to the `(m + 1)`-fold loops. -/
noncomputable def loopedStep (m : ℕ) : loopedTangles n k m ⟶ loopedTangles n k (m + 1) :=
  Functor.whiskerLeft (insertOnes n k m).op (Tang.stabilisationDelooped (k + m) n)

/-- The sequence of the looped tangle categories, each delooped `k` times. -/
noncomputable def loopedSequence : ℕ ⥤ NUpleSimplicialSpace.{0} (k + n) :=
  Functor.ofSequence (loopedStep n k)

/-- Putting one more `⦋1⦌` first or last gives the same multi-indices, read in the same length. -/
theorem insertIndex_insertOnes_heq : ∀ m : ℕ,
    HEq (insertIndex k n ⋙ insertOnes n (k + 1) m) (insertOnes n k (m + 1))
  | 0 => HEq.rfl
  | m + 1 => by
    have key : ∀ {a b : ℕ} (_ : a = b)
        (F : (Fin (k + n) → SimplexCategory) ⥤ (Fin (a + n) → SimplexCategory))
        (G : (Fin (k + n) → SimplexCategory) ⥤ (Fin (b + n) → SimplexCategory)),
        HEq F G → HEq (F ⋙ insertIndex a n) (G ⋙ insertIndex b n) := by
      rintro a b rfl F G h
      rw [eq_of_heq h]
    exact key (Nat.add_right_comm k 1 m) _ _ (insertIndex_insertOnes_heq m)

variable {n} in
/-- The loops of the `m`-fold loops of a family of deloopings are its `(m + 1)`-fold loops. -/
theorem insertIndex_comp_insertOnes (P : ∀ a, NUpleSimplicialSpace.{0} (a + n)) (m : ℕ) :
    (insertIndex k n).op ⋙ (insertOnes n (k + 1) m).op ⋙ P (k + 1 + m) =
      (insertOnes n k (m + 1)).op ⋙ P (k + (m + 1)) := by
  have key : ∀ {a b : ℕ} (_ : a = b)
      (F : (Fin (k + n) → SimplexCategory) ⥤ (Fin (a + n) → SimplexCategory))
      (G : (Fin (k + n) → SimplexCategory) ⥤ (Fin (b + n) → SimplexCategory)),
      HEq F G → F.op ⋙ P a = G.op ⋙ P b := by
    rintro a b rfl F G h
    rw [eq_of_heq h]
  exact key (Nat.add_right_comm k 1 m) _ _ (insertIndex_insertOnes_heq n k m)

variable {n} in
/-- The identifications of the loops are natural in the family. -/
theorem whiskerLeft_insertIndex_insertOnes {P Q : ∀ a, NUpleSimplicialSpace.{0} (a + n)}
    (t : ∀ a, P a ⟶ Q a) (m : ℕ) :
    Functor.whiskerLeft (insertIndex k n).op
          (Functor.whiskerLeft (insertOnes n (k + 1) m).op (t (k + 1 + m))) ≫
        eqToHom (insertIndex_comp_insertOnes k Q m) =
      eqToHom (insertIndex_comp_insertOnes k P m) ≫
        Functor.whiskerLeft (insertOnes n k (m + 1)).op (t (k + (m + 1))) := by
  have key : ∀ {a b : ℕ} (_ : a = b)
      (F : (Fin (k + n) → SimplexCategory) ⥤ (Fin (a + n) → SimplexCategory))
      (G : (Fin (k + n) → SimplexCategory) ⥤ (Fin (b + n) → SimplexCategory)) (_ : HEq F G)
      (h₁ : F.op ⋙ P a = G.op ⋙ P b) (h₂ : F.op ⋙ Q a = G.op ⋙ Q b),
      Functor.whiskerLeft F.op (t a) ≫ eqToHom h₂ =
        eqToHom h₁ ≫ Functor.whiskerLeft G.op (t b) := by
    rintro a b rfl F G h h₁ h₂
    obtain rfl := eq_of_heq h
    simp
  exact key (Nat.add_right_comm k 1 m) _ _ (insertIndex_insertOnes_heq n k m) _ _

/-- The identifications commute with stabilisation. -/
theorem insertIndex_loopedStep (m : ℕ) :
    Functor.whiskerLeft (insertIndex k n).op (loopedStep n (k + 1) m) ≫
        eqToHom (insertIndex_comp_insertOnes k (Tang 0 · n) (m + 1)) =
      eqToHom (insertIndex_comp_insertOnes k (Tang 0 · n) m) ≫ loopedStep n k (m + 1) :=
  whiskerLeft_insertIndex_insertOnes k (fun a => Tang.stabilisationDelooped a n) m

/-- The shift of `ℕ` by one is final. -/
theorem succ_functor_final :
    (monotone_id.add_const 1 : Monotone fun m : ℕ => m + 1).functor.Final :=
  Functor.final_of_exists_of_isFiltered _ (fun d => ⟨d, ⟨homOfLE (Nat.le_add_right d 1)⟩⟩)
    fun {_ c} _ _ => ⟨c, 𝟙 c, Subsingleton.elim _ _⟩

/-- The colimit for `k` is the loops of the colimit for `k + 1`: the loops of the `m`-th stage of
the latter are the stage `m + 1` of the former. -/
noncomputable def colimitLoopIso :
    colimit (loopedSequence n k) ≅ (insertIndex k n).op ⋙ colimit (loopedSequence n (k + 1)) :=
  let W := (Functor.whiskeringLeft _ _ SSet.{0}).obj (insertIndex k n).op
  let t : loopedSequence n (k + 1) ⋙ W ⟶
      (monotone_id.add_const 1 : Monotone fun m : ℕ => m + 1).functor ⋙ loopedSequence n k :=
    NatTrans.ofSequence (fun m => eqToHom (insertIndex_comp_insertOnes k (Tang 0 · n) m))
      fun m => by
        simp only [loopedSequence, Functor.comp_map, Functor.ofSequence_map_homOfLE_succ]
        refine (insertIndex_loopedStep n k m).trans (congrArg (_ ≫ ·) ?_)
        exact (Functor.ofSequence_map_homOfLE_succ (loopedStep n k) (m + 1)).symm
  haveI := succ_functor_final
  have : IsIso t :=
    have (m : ℕ) : IsIso (t.app m) :=
      (eqToIso (insertIndex_comp_insertOnes k (Tang 0 · n) m)).isIso_hom
    NatIso.isIso_of_isIso_app t
  (preservesColimitIso W (loopedSequence n (k + 1)) ≪≫ HasColimit.isoOfNatIso (asIso t) ≪≫
    Functor.Final.colimitIso _ (loopedSequence n k)).symm

/-- The symmetric monoidal `(∞, n)`-category `Bord^fr_n` of framed cobordisms, as the family of its
`E_k`-monoidal structures, `k ≥ 0`, with their identifications.  The `E_k`-monoidal one is the
colimit over `ℓ = k + m ≥ k` of the `E_ℓ`-monoidal categories of looped framed tangles of
codimension `ℓ`, each regarded as `E_k`-monoidal.  The second component is the isomorphism of the
`E_k`-monoidal structure with the one that underlies the `E_(k+1)`-monoidal structure.  For `k = 0`
the family gives the category itself, the colimit of all `Ω^ℓ Tang^fr_{n⊂n+ℓ}`.

See more: ayala-francis-cobordism-hypothesis p.27
See more: ayala-francis-cobordism-hypothesis p.26
See more: ayala-francis-cobordism-hypothesis p.27
Convention: Tang^fr_{n⊂n+ℓ} is `Tang 0 ℓ n`; an E_k-algebra in flagged (∞,n)-categories is its k-fold delooping, so restricting to E_k sets the last ℓ−k of the first ℓ indices to 1; flagged, so not completed; symmetric monoidal: the family in k; sequential colimits, levelwise in sSet, are homotopy colimits. -/
noncomputable def framedCobordisms :
    Σ A : ∀ k, NUpleSimplicialSpace.{0} (k + n), ∀ k, A k ≅ (insertIndex k n).op ⋙ A (k + 1) :=
  ⟨fun k => colimit (loopedSequence n k), colimitLoopIso n⟩

end HigherTangle
