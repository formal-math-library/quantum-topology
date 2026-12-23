import Canon.InfinityCat.LittleCubesAlgebras.Sanity
import Canon.Published2.LittleCubes.Reversal

namespace Published2.LittleCubesReversalSanity

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat Published2.LittleCubes

universe u

variable {k : ℕ} (ε ε' : Fin k → ℤˣ) (σ σ' : Equiv.Perm (Fin k)) {P : SSet.{u}} (q : P ⟶ NFin.{u})

theorem conjAlgebras_ι : conjAlgebras ε σ q ≫ (operadAlgebras (LittleCubesOperad.liftProj k) q).ι =
    (operadAlgebras (LittleCubesOperad.liftProj k) q).ι ≫
      (MonoidalClosed.pre (SSet.uliftFunctor.map (conjOperad ε σ))).app P :=
  rfl

theorem conjAlgebras_one : conjAlgebras (k := k) 1 1 q = 𝟙 _ := by
  rw [← cancel_mono (operadAlgebras (LittleCubesOperad.liftProj k) q).ι, conjAlgebras_ι,
    conjOperad_one, CategoryTheory.Functor.map_id]
  exact (congrArg (fun α => (operadAlgebras (LittleCubesOperad.liftProj k) q).ι ≫ α.app P)
    (MonoidalClosed.pre_id _)).trans ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The signed permutations act from the right. -/
theorem conjAlgebras_comp : conjAlgebras ε σ q ≫ conjAlgebras ε' σ' q =
    conjAlgebras (fun i => ε i * ε' (σ i)) (σ' * σ) q := by
  rw [← cancel_mono (operadAlgebras (LittleCubesOperad.liftProj k) q).ι, Category.assoc,
    conjAlgebras_ι, conjAlgebras_ι, ← conjOperad_conjOperad, CategoryTheory.Functor.map_comp]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (conjAlgebras_ι ε σ q)).trans
    ((Category.assoc _ _ _).trans ?_))
  exact congrArg (fun α => (operadAlgebras (LittleCubesOperad.liftProj k) q).ι ≫ α.app P)
    (MonoidalClosed.pre_map _ _).symm

/-- The value of the image of an algebra on an operation is its value on the conjugate of the
operation. -/
theorem conjAlgebras_edge (A : (operadAlgebras (LittleCubesOperad.liftProj k) q : SSet.{u}) _⦋0⦌)
    {m n : CubeFam k} (f : m ⟶ n) :
    ((homVertexEquiv _ _).symm ((conjAlgebras ε σ q).app _ A).1).app (op ⦋1⦌)
        (ULift.up (LittleCubesOperad.edge f)) =
      ((homVertexEquiv _ _).symm A.1).app _ (ULift.up (LittleCubesOperad.edge
        ((CoherentNerve.underlying (conjFunctor ε σ)).map f))) :=
  congrArg (fun e => ((homVertexEquiv _ _).symm A.1).app (op ⦋1⦌) (ULift.up e))
    (conjOperad_app_edge ε σ f)

/-- In a symmetric monoidal ∞-category the action is one on the `E_k`-algebras. -/
noncomputable example (C : SymmetricMonoidalInfinityCategory.{u}) :
    (littleCubesAlgebras k C : SSet.{u}) ⟶ (littleCubesAlgebras k C : SSet.{u}) :=
  conjAlgebras ε σ C.proj

/-! ### Monoids -/

open TypeProd

theorem prod_reverse {M : Type} [Monoid M] (mul : M → M → M) (h : ∀ a b : M, mul a b = b * a)
    (L : List M) : L.reverse.prod = L.foldr mul 1 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.reverse_cons, List.prod_append, List.prod_singleton, ih, List.foldr_cons, h]

/-- The reflection puts the intervals in the opposite order. -/
theorem fibreList_conj {m n : ℕ} {f g : CubeFam.Hom 1 m n}
    (h : g.1 = fun i => (f.1 i).map id fun s => ⟨s.1, conj (-1) 1 s.2⟩) (hi : g.index = f.index)
    (j : Fin n) : fibreList g j = (fibreList f j).reverse := by
  have hc (i) (hj : f.index i = some j) : centre (g.1 i) = -centre (f.1 i) := by
    obtain ⟨c, hc, hc'⟩ := exists_of_index_eq_some hj
    rw [hc', h]
    change centre (Sum.map _ _ (f.1 i)) = _
    rw [hc]
    change ((-1 : ℤˣ) : ℤ) * c.shift 0 = _
    norm_num
  refine fibreList_eq _ _ _ (fun i => ?_) (List.pairwise_reverse.2 ?_)
  · rw [List.mem_reverse, mem_fibreList, hi]
  · refine (pairwise_fibreList f j).imp_of_mem fun {i i'} hm hm' hlt => ?_
    rw [hc _ (mem_fibreList.1 hm), hc _ (mem_fibreList.1 hm')]
    exact neg_lt_neg hlt

variable {M : Type} (m m' : Monoid M) (h : ∀ a b : M, m'.mul a b = m.mul b a)
include h

theorem orderedProd_conj {a b : ℕ} {f g : CubeFam.Hom 1 a b}
    (hg : g.1 = fun i => (f.1 i).map id fun s => ⟨s.1, conj (-1) 1 s.2⟩) (hi : g.index = f.index)
    (j : Fin b) (x : ∀ i, f.index i = some j → M) :
    @orderedProd _ _ M m g j (fun i h => x i (hi ▸ h)) = @orderedProd _ _ M m' f j x := by
  have h₁ : m.one = m'.one := (m'.one_mul m.one).symm.trans ((h _ _).trans (m.one_mul _))
  unfold orderedProd
  rw [fibreList_conj hg hi, List.map_reverse]
  have h₂ (i) : (if h : g.index i = some j then x i (hi ▸ h) else m.one) =
      if h : f.index i = some j then x i h else m'.one := by
    by_cases h' : f.index i = some j
    · rw [dif_pos h', dif_pos (hi ▸ h')]
    · rw [dif_neg h', dif_neg (hi ▸ h'), h₁]
  refine (@prod_reverse M m m'.mul h _).trans ?_
  exact (congrArg (fun L => List.foldr m'.mul m.one L) (List.map_congr_left fun i _ => h₂ i)).trans
    (congrArg (fun o => List.foldr m'.mul o _) h₁)

theorem monoidFunctor_map_conj {a b : CubeFam 1} (f : a ⟶ b) :
    (@monoidFunctor M m).map ((CoherentNerve.underlying (conjFunctor (-1) 1)).map f) =
      (@monoidFunctor M m').map f :=
  hom_ext (indexFunctor_map_conjFunctor _ _ _) fun j x => orderedProd_conj m m' h
    (underlying_conjFunctor_map _ _ _) (indexFunctor_map_conjFunctor _ _ _) j fun i hi =>
      x i ((congrFun (indexFunctor_map_conjFunctor _ _ _) i).trans hi)

/-- The reversal of the algebra of a monoid over the little intervals in sets is the algebra of the
opposite monoid. -/
theorem conjAlgebras_monoid :
    (conjAlgebras (-1) 1 proj).app (op ⦋0⦌)
        ⟨_, @LittleCubesAlgebrasSanity.monoid_mem M m⟩ =
      ⟨_, @LittleCubesAlgebrasSanity.monoid_mem M m'⟩ := by
  have key : SSet.uliftFunctor.map (conjOperad (-1) 1) ≫ @monoidAlgebra M m =
      @monoidAlgebra M m' := by
    ext d S
    refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j g => heq_of_eq ?_
    refine (congrArg (@monoidFunctor M m).map (CoherentNerve.underlying_comp_map _ _ _)).trans ?_
    exact monoidFunctor_map_conj m m' h _
  exact Subtype.ext (congrArg (homVertexEquiv _ _) key)

end Published2.LittleCubesReversalSanity
