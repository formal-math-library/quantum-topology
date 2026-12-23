import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.SSet.CommaNerve
import Canon.Tangle.Higher.BordColimit.Sanity
import Canon.Tangle.Higher.FramedCobordisms.Deloopings
import Canon.Tangle.Higher.ToBord.Sanity

/-!
# Tests for the framed cobordism category

* The first stage of the `k`-fold delooping is the delooped tangles of codimension `k`; later
  stages insert `⦋1⦌` and keep the other entries.
* A step puts a tangle into the hyperplane of the new coordinate; framed points go to framed
  points, and all of them are one object of the colimit.
* The identification of the `k`-fold delooping with the loops of the next restricts to
  stabilisation on the tangles of codimension `k`.
* The universal property: maps from the tangles of all codimensions to the deloopings of a
  symmetric monoidal category that respect stabilisation factor through the framed cobordisms, and
  only in one way.
* Tangles with different manifolds stay different; the map to the framed bordisms respects the
  identifications.
* The underlying category, the case `k = 0`, is the colimit of `Tang.stabilisationSequence`, so
  at every level it has the homotopy type of the framed bordisms.
* The framed point is not the empty cobordism, and there are at least three objects for `n = 0`.
-/

namespace HigherTangle

namespace FramedCobordismsSanity

open CategoryTheory Simplicial Opposite Limits HigherBord HigherCat InfinityCat

variable (n k : ℕ)

/-- The stages are the looped tangle categories. -/
theorem sequence_obj (m : ℕ) :
    (loopedSequence n k).obj m = (insertOnes n k m).op ⋙ Tang 0 (k + m) n :=
  rfl

/-- Without loops it is the delooped tangles. -/
theorem sequence_obj_zero : (loopedSequence n k).obj 0 = Tang 0 k n :=
  rfl

/-- One more loop puts `⦋1⦌` at the new place and keeps every other entry. -/
theorem insertOnes_succ (m : ℕ) (b : Fin (k + n) → SimplexCategory) :
    (insertOnes n k (m + 1)).obj b (newCoord (k + m) n) = ⦋1⦌ ∧
      ∀ j, (insertOnes n k (m + 1)).obj b (skipNew (k + m) n j) = (insertOnes n k m).obj b j := by
  have key : ∀ (x : Fin (k + m + n) → SimplexCategory) (i : Fin (k + m + 1 + n))
      (o : Option (Fin (k + m + n))), insertSlot (k + m) n i = o →
      (insertIndex (k + m) n).obj x i = o.elim ⦋1⦌ x := by
    intro x i o h
    rw [insertIndex_eq]
    subst h
    cases hi : insertSlot (k + m) n i <;> simp [selectIndex, hi]
  exact ⟨key _ _ _ (insertSlot_newCoord (m := k + m) (k := n)),
    fun j => key _ _ _ (insertSlot_skipNew j)⟩

/-- A step places a tangle in the hyperplane where the new coordinate vanishes. -/
theorem mem_step (m : ℕ) (b : Fin (k + n) → SimplexCategory) (l : ℕ)
    (σ : TangSimplex 0 (k + m) n (fun i => ((insertOnes n k m).obj b i).len) l)
    (x : Total 0 (k + m + 1 + n) l) :
    x ∈ (show TangSimplex 0 (k + m + 1) n
        (fun i => ((insertOnes n k (m + 1)).obj b i).len) l from
      ((loopedStep n k m).app (op b)).app (op ⦋l⦌) σ).M ↔
      dropNew x ∈ σ.M ∧ x.2.1 (newCoord (k + m) n) = 0 :=
  Iff.rfl

/-- A step sends the framed point to the framed point, so they are one object of the colimit. -/
theorem step_point (m : ℕ) (b : Fin (k + n) → SimplexCategory) :
    ((loopedStep n k m).app (op b)).app (op ⦋0⦌)
        (TangSimplex.point 0 (k + m) n (fun i => ((insertOnes n k m).obj b i).len) 0) =
      TangSimplex.point 0 (k + m + 1) n (fun i => ((insertOnes n k (m + 1)).obj b i).len) 0 :=
  TangSimplex.insertCoord_point (K := (insertOnes n k m).obj b)

/-- The identification with the loops of the next delooping shifts the stages by one. -/
theorem ι_loops (m : ℕ) :
    Functor.whiskerLeft (insertIndex k n).op (colimit.ι (loopedSequence n (k + 1)) m) ≫
        ((framedCobordisms n).2 k).inv =
      eqToHom (insertIndex_comp_insertOnes k (Tang 0 · n) m) ≫
        colimit.ι (loopedSequence n k) (m + 1) :=
  ι_colimitLoopIso_inv n k m

/-- On the tangles of codimension `k` the identification with the loops is stabilisation. -/
theorem ι_hom :
    colimit.ι (loopedSequence n k) 0 ≫ ((framedCobordisms n).2 k).hom =
      Tang.stabilisationDelooped k n ≫ Functor.whiskerLeft (insertIndex k n).op
        (colimit.ι (loopedSequence n (k + 1)) 0) := by
  refine (Iso.eq_comp_inv ((framedCobordisms n).2 k)).mp (Eq.symm ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (Tang.stabilisationDelooped k n ≫ ·)
    ((ι_loops n k 0).trans (Category.id_comp _))).trans ?_)
  have h := colimit.w (loopedSequence n k) (homOfLE (Nat.le_add_right 0 1))
  rwa [loopedSequence, Functor.ofSequence_map_homOfLE_succ] at h

/-- The framed cobordisms are the value of the left adjoint: maps of the tangles to the deloopings
of a symmetric monoidal category that respect stabilisation extend uniquely to them. -/
theorem existsUnique_desc {B : ∀ k, NUpleSimplicialSpace.{0} (k + n)}
    (e : ∀ k, B k ≅ (insertIndex k n).op ⋙ B (k + 1)) (f : ∀ k, Tang 0 k n ⟶ B k)
    (hf : ∀ k, f k ≫ (e k).hom =
      Tang.stabilisationDelooped k n ≫ Functor.whiskerLeft (insertIndex k n).op (f (k + 1))) :
    ∃! g : ∀ k, (framedCobordisms n).1 k ⟶ B k,
      (∀ k, ((framedCobordisms n).2 k).hom ≫
        Functor.whiskerLeft (insertIndex k n).op (g (k + 1)) = g k ≫ (e k).hom) ∧
      ∀ k, colimit.ι (loopedSequence n k) 0 ≫ g k = f k :=
  ⟨framedCobordisms.desc e f hf, ⟨framedCobordisms.hom_desc hf, framedCobordisms.ι_desc hf⟩,
    fun _ hg => framedCobordisms.hom_ext e hg.1 (framedCobordisms.hom_desc hf) fun k =>
      (hg.2 k).trans (framedCobordisms.ι_desc hf k).symm⟩

/-- On the tangles the map to the bordisms forgets the embedding. -/
theorem ι_toBord :
    colimit.ι (loopedSequence n k) 0 ≫ framedCobordisms.toBord n k = Tang.toBord k n :=
  framedCobordisms.ι_desc _ k

/-- The map to the bordisms respects the identifications with loops. -/
theorem toBord_loops :
    ((framedCobordisms n).2 k).hom ≫
        Functor.whiskerLeft (insertIndex k n).op (framedCobordisms.toBord n (k + 1)) =
      framedCobordisms.toBord n k ≫
        eqToHom (insertIndex_comp_underlyingEm k (PBordFrGamma n n)).symm :=
  framedCobordisms.hom_desc _ k

/-- Tangles that become equal have the same manifold. -/
theorem M_eq_of_ι_eq {K : Fin (k + n) → SimplexCategory} {l : ℕ}
    (σ τ : TangSimplex 0 k n (fun i => (K i).len) l)
    (h : ((colimit.ι (loopedSequence n k) 0).app (op K)).app (op ⦋l⦌) σ =
      ((colimit.ι (loopedSequence n k) 0).app (op K)).app (op ⦋l⦌) τ) : σ.M = τ.M := by
  have key (υ : TangSimplex 0 k n (fun i => (K i).len) l) :
      ((framedCobordisms.toBord n k).app (op K)).app (op ⦋l⦌)
        (((colimit.ι (loopedSequence n k) 0).app (op K)).app (op ⦋l⦌) υ) = ToBordSanity.tuple υ :=
    congrArg (fun φ => (φ.app (op K)).app (op ⦋l⦌) υ) (ι_toBord n k)
  have ht : ToBordSanity.tuple σ = ToBordSanity.tuple τ :=
    (key σ).symm.trans ((congrArg _ h).trans (key τ))
  have hle (υ ω : TangSimplex 0 k n (fun i => (K i).len) l)
      (h : ToBordSanity.tuple υ = ToBordSanity.tuple ω) : υ.M ⊆ ω.M := fun x hx => by
    obtain ⟨β, hβ⟩ := ToBordSanity.mem_support υ hx
    rw [h, ToBordSanity.support_entry] at hβ
    obtain ⟨y, hy, -, hxy⟩ := hβ
    have := congrArg unsquashTotal (Total.toInf_injective hxy)
    rw [unsquashTotal_squashTotal, unsquashTotal_squashTotal] at this
    exact this ▸ hy
  exact (hle σ τ ht).antisymm (hle τ σ ht.symm)

/-- The loops of the category itself are those of `Tang.stabilisationSequence`. -/
theorem zeroIndex_insertOnes_heq (m : ℕ) :
    HEq (prependIndexFunctor (fun _ : Fin 0 => ⦋1⦌) n ⋙ insertOnes n 0 m)
      (prependIndexFunctor (fun _ : Fin m => ⦋1⦌) n) := by
  induction m with
  | zero => exact HEq.rfl
  | succ m ih =>
    have key : ∀ {a b : ℕ} (_ : a = b)
        (F : (Fin n → SimplexCategory) ⥤ (Fin (a + n) → SimplexCategory))
        (G : (Fin n → SimplexCategory) ⥤ (Fin (b + n) → SimplexCategory)),
        HEq F G → HEq (F ⋙ insertIndex a n) (G ⋙ insertIndex b n) := by
      rintro a b rfl F G h
      rw [eq_of_heq h]
    rw [prependIndexFunctor_one_succ]
    exact key (Nat.zero_add m) _ _ ih

/-- The stages of the category itself. -/
theorem zeroIndex_loopedTangles (m : ℕ) :
    (prependIndexFunctor (fun _ : Fin 0 => ⦋1⦌) n).op ⋙ loopedTangles n 0 m =
      (Tang.stabilisationSequence n).obj m := by
  have key : ∀ {a b : ℕ} (_ : a = b)
      (F : (Fin n → SimplexCategory) ⥤ (Fin (a + n) → SimplexCategory))
      (G : (Fin n → SimplexCategory) ⥤ (Fin (b + n) → SimplexCategory)),
      HEq F G → F.op ⋙ Tang 0 a n = G.op ⋙ Tang 0 b n := by
    rintro a b rfl F G h
    rw [eq_of_heq h]
  exact key (Nat.zero_add m) _ _ (zeroIndex_insertOnes_heq n m)

/-- The category itself is the colimit of the sequence of looped tangle categories. -/
theorem underlying_iso_stabilisation :
    Nonempty ((prependIndexFunctor (fun _ : Fin 0 => ⦋1⦌) n).op ⋙ (framedCobordisms n).1 0 ≅
      colimit (Tang.stabilisationSequence n)) := by
  let W := (Functor.whiskeringLeft _ _ SSet.{0}).obj
    (prependIndexFunctor (fun _ : Fin 0 => ⦋1⦌) n).op
  let t : loopedSequence n 0 ⋙ W ⟶ Tang.stabilisationSequence n :=
    NatTrans.ofSequence (fun m => eqToHom (zeroIndex_loopedTangles n m)) fun m => by
      simp only [loopedSequence, Tang.stabilisationSequence, Functor.comp_map,
        Functor.ofSequence_map_homOfLE_succ]
      have key : ∀ {a b : ℕ} (_ : a = b)
          (F : (Fin n → SimplexCategory) ⥤ (Fin (a + n) → SimplexCategory))
          (G : (Fin n → SimplexCategory) ⥤ (Fin (b + n) → SimplexCategory)) (_ : HEq F G)
          (P : (Fin n → SimplexCategory) ⥤ (Fin (b + 1 + n) → SimplexCategory))
          (e : P = G ⋙ insertIndex b n)
          (h₁ : F.op ⋙ Tang 0 a n = G.op ⋙ Tang 0 b n)
          (h₂ : F.op ⋙ (insertIndex a n).op ⋙ Tang 0 (a + 1) n = P.op ⋙ Tang 0 (b + 1) n),
          Functor.whiskerLeft F.op (Tang.stabilisationDelooped a n) ≫ eqToHom h₂ =
            eqToHom h₁ ≫ Functor.whiskerLeft G.op (Tang.stabilisationDelooped b n) ≫
              eqToHom (congrArg (fun Q => Functor.op Q ⋙ Tang 0 (b + 1) n) e.symm) := by
        rintro a b rfl F G h P rfl h₁ h₂
        obtain rfl := eq_of_heq h
        simp
      exact key (Nat.zero_add m) _ _ (zeroIndex_insertOnes_heq n m) _
        (prependIndexFunctor_one_succ m n) _ _
  have : IsIso t := by
    have : ∀ m, IsIso (t.app m) := fun m => (eqToIso (zeroIndex_loopedTangles n m)).isIso_hom
    exact NatIso.isIso_of_isIso_app t
  exact ⟨preservesColimitIso W (loopedSequence n 0) ≪≫ HasColimit.isoOfNatIso (asIso t)⟩

/-- At every level the category has the homotopy type of the framed bordisms. -/
theorem exists_weakEquivalence (b : (Fin n → SimplexCategory)ᵒᵖ) :
    ∃ f : ((prependIndexFunctor (fun _ : Fin 0 => ⦋1⦌) n).op ⋙ (framedCobordisms n).1 0).obj b ⟶
        ((PBordFrGamma n n).obj (1 : ℕ)).obj b, IsWeakEquivalence f := by
  obtain ⟨e⟩ := underlying_iso_stabilisation n
  exact ⟨(e.app b).hom ≫ (Tang.colimitToBord n).app b,
    (isWeakEquivalence_of_isIso (e.app b).hom).comp
      (BordColimitSanity.colimitToBord_isWeakEquivalence n b)⟩

/-- The category has two different objects, the point and the empty manifold. -/
theorem exists_ne (b : Fin n → SimplexCategory) (hb : ∀ j, b j = ⦋0⦌) :
    ∃ x y : (((prependIndexFunctor (fun _ : Fin 0 => ⦋1⦌) n).op ⋙
      (framedCobordisms n).1 0).obj (op b)) _⦋0⦌, x ≠ y := by
  obtain ⟨e⟩ := underlying_iso_stabilisation n
  let E := ((e.app (op b)).app (op ⦋0⦌)).toEquiv
  exact ⟨_, _, fun h => (BordColimitSanity.ι_point_ne_empty 0 n b hb).2 (E.symm.injective h)⟩

/-- In dimension `0` the category has at least three objects: no points, one and two. -/
theorem exists_three (b : Fin 0 → SimplexCategory) :
    ∃ x y z : (((prependIndexFunctor (fun _ : Fin 0 => ⦋1⦌) 0).op ⋙
      (framedCobordisms 0).1 0).obj (op b)) _⦋0⦌, x ≠ y ∧ y ≠ z ∧ x ≠ z := by
  obtain ⟨e⟩ := underlying_iso_stabilisation 0
  let E := ((e.app (op b)).app (op ⦋0⦌)).toEquiv
  choose x hx using BordColimitSanity.colimitToBord_point_counts b
  have hne : ∀ i j, i ≠ j → E.symm (x i) ≠ E.symm (x j) := fun i j hij h => by
    have h' := hx i
    rw [E.symm.injective h, hx j] at h'
    exact hij h'.symm
  exact ⟨_, _, _, hne 0 1 (by omega), hne 1 2 (by omega), hne 0 2 (by omega)⟩

end FramedCobordismsSanity

end HigherTangle
