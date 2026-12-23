import Canon.StatementNotions.SimplicialMonoidChains.Shuffle
import Canon.Lemmas.StatementNotions.ChainPairing.ShuffleMap
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex

/-!
# Tests for the shuffle product of two simplices

* Two edges have the difference of the two triangles of a square as their product, and a triangle
  and an edge the alternating sum of the three tetrahedra of a prism.
* A vertex moves through no steps: the product with it is one simplex.
* The product of the top simplices of two standard simplices has every nondegenerate simplex of
  top dimension of their product once, with a sign, and no other simplex.
* The products obey the Leibniz rule: they are the values of a chain map.  For the singular simplices
  of two spaces it is one of the chain maps of the theorem of Eilenberg and Zilber.
* The products are associative, and commutative up to the sign of Koszul.
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite
open ChainFactorization.EilenbergZilber FieldTheoryResults.BlobAction

universe u

namespace StatementNotions.ShuffleChainSanity

open ChainPairing

variable (R : Type u) [CommRing R] {K L M : SSet.{u}}

/-- A shuffle from the number of its steps before each vertex. -/
theorem climb_eq {n p : ℕ} (S : Finset (Fin n)) (hS : S.card = p) (θ : ⦋n⦌ ⟶ ⦋p⦌)
    (h : ∀ k, ((θ k : Fin (p + 1)) : ℕ) = (S.filter fun i => i.castSucc < k).card) :
    climb S hS = θ :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => Fin.ext (h k).symm))

/-- The product of two edges is the difference of the two triangles of a square. -/
theorem edge_edge (σ : K _⦋1⦌) (τ : L _⦋1⦌) :
    shuffleChain R (n := 2) rfl σ τ =
      simplexChain R (prodSimplex (K.σ 1 σ) (L.σ 0 τ)) -
        simplexChain R (prodSimplex (K.σ 0 σ) (L.σ 1 τ)) := by
  rw [shuffleChain, show (Finset.univ : Finset {S : Finset (Fin 2) // S.card = 1}) =
    {⟨{0}, rfl⟩, ⟨{1}, rfl⟩} by decide, Finset.sum_pair (by decide),
    climb_eq _ _ (SimplexCategory.σ 1) (by decide), climb_eq _ _ (SimplexCategory.σ 0) (by decide),
    climb_eq _ _ (SimplexCategory.σ 0) (by decide), climb_eq _ _ (SimplexCategory.σ 1) (by decide),
    show shuffleSign {(0 : Fin 2)} = 1 by decide, show shuffleSign {(1 : Fin 2)} = -1 by decide,
    one_smul, neg_one_smul, ← sub_eq_add_neg]
  rfl

/-- The product of a triangle and an edge is the alternating sum of the three tetrahedra of a
prism. -/
theorem triangle_edge (σ : K _⦋2⦌) (τ : L _⦋1⦌) :
    shuffleChain R (n := 3) rfl σ τ =
      simplexChain R (prodSimplex (K.σ 2 σ) (L.σ 1 (L.σ 0 τ))) -
        simplexChain R (prodSimplex (K.σ 1 σ) (L.σ 2 (L.σ 0 τ))) +
          simplexChain R (prodSimplex (K.σ 0 σ) (L.σ 2 (L.σ 1 τ))) := by
  rw [shuffleChain, show (Finset.univ : Finset {S : Finset (Fin 3) // S.card = 2}) =
    {⟨{0, 1}, rfl⟩, ⟨{0, 2}, rfl⟩, ⟨{1, 2}, rfl⟩} by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), climb_eq _ _ (SimplexCategory.σ 2) (by decide),
    climb_eq _ _ (SimplexCategory.σ 1 ≫ SimplexCategory.σ 0) (by decide),
    climb_eq _ _ (SimplexCategory.σ 1) (by decide),
    climb_eq _ _ (SimplexCategory.σ 2 ≫ SimplexCategory.σ 0) (by decide),
    climb_eq _ _ (SimplexCategory.σ 0) (by decide),
    climb_eq _ _ (SimplexCategory.σ 2 ≫ SimplexCategory.σ 1) (by decide),
    show shuffleSign {(0 : Fin 3), 1} = 1 by decide,
    show shuffleSign {(0 : Fin 3), 2} = -1 by decide,
    show shuffleSign {(1 : Fin 3), 2} = 1 by decide, one_smul, neg_one_smul, one_smul, ← add_assoc,
    ← sub_eq_add_neg]
  simp only [op_comp, Functor.map_comp]
  rfl

/-- All steps. -/
theorem climb_univ {n : ℕ} (S : Finset (Fin n)) (hS : S.card = n) : climb S hS = 𝟙 _ :=
  climb_eq _ _ _ fun k => by
    rw [(Finset.card_eq_iff_eq_univ S).1 (hS.trans (Fintype.card_fin n).symm)]
    exact ((Fintype.card_subtype _).symm.trans
      (Fintype.card_fin_lt_of_le (Nat.le_of_lt_succ k.2))).symm

/-- The product of a vertex and a simplex is the simplex, at this vertex. -/
theorem vertex_left {n : ℕ} (σ : K _⦋0⦌) (τ : L _⦋n⦌) :
    shuffleChain R (zero_add n) σ τ =
      simplexChain R (prodSimplex (K.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op σ) τ) := by
  have h : ∀ S : {S : Finset (Fin n) // S.card = 0}, S = ⟨∅, rfl⟩ :=
    fun S => Subtype.ext (Finset.card_eq_zero.1 S.2)
  have : Unique {S : Finset (Fin n) // S.card = 0} := ⟨⟨⟨∅, rfl⟩⟩, h⟩
  rw [shuffleChain, Fintype.sum_unique, h default, climb_univ,
    show shuffleSign (∅ : Finset (Fin n)) = 1 by simp [shuffleSign], one_smul, op_id, L.map_id,
    Subsingleton.elim (climb _ _)]
  rfl

/-- The product of a simplex and a vertex is the simplex, at this vertex. -/
theorem vertex_right {n : ℕ} (σ : K _⦋n⦌) (τ : L _⦋0⦌) :
    shuffleChain R (add_zero n) σ τ =
      simplexChain R (prodSimplex σ (L.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op τ)) := by
  have h : ∀ S : {S : Finset (Fin n) // S.card = n}, S = ⟨Finset.univ, Finset.card_fin n⟩ :=
    fun S => Subtype.ext ((Finset.card_eq_iff_eq_univ _).1 (S.2.trans (Fintype.card_fin n).symm))
  have : Unique {S : Finset (Fin n) // S.card = n} := ⟨⟨⟨Finset.univ, Finset.card_fin n⟩⟩, h⟩
  rw [shuffleChain, Fintype.sum_unique, h default, climb_univ,
    show shuffleSign (Finset.univ : Finset (Fin n)) = 1 by simp [shuffleSign], one_smul, op_id,
    K.map_id, Subsingleton.elim (climb _ _)]
  rfl

/-- **Leibniz rule.**  The products of simplices are the values of a chain map. -/
theorem exists_chainMap (K L : SSet.{u}) :
    ∃ f : K.chainComplex (ModuleCat.of R R) ⊗ L.chainComplex (ModuleCat.of R R) ⟶
        (K ⊗ L).chainComplex (ModuleCat.of R R),
      ∀ {n p q : ℕ} (h : p + q = n) (σ : K _⦋p⦌) (τ : L _⦋q⦌),
        pairing f h (simplexChain R σ) (simplexChain R τ) = shuffleChain R h σ τ :=
  ⟨shuffleMap R K L, pairing_shuffleMap R⟩

/-- The products are associative. -/
theorem shuffleMap_assoc (K L M : SSet.{u}) :
    shuffleMap R K L ▷ _ ≫ shuffleMap R (K ⊗ L) M ≫
        SSet.chainComplexMap (α_ K L M).hom (ModuleCat.of R R) =
      (α_ _ _ _).hom ≫ _ ◁ shuffleMap R L M ≫ shuffleMap R K (L ⊗ M) := by
  have e (K L : SSet.{u}) : shuffleMap R K L = ezHom R (fun _ => prodSimplex) map_prodSimplex :=
    (Category.comp_id _).symm.trans ((congrArg _ (CategoryTheory.Functor.map_id _ _).symm).trans
      (shuffleMap_comp R (𝟙 _) _ _ fun _ _ _ => rfl))
  rw [shuffleMap_comp R (α_ K L M).hom (fun n a b => (α_ K L M).hom.app _ (prodSimplex a b))
    (fun _ _ _ => rfl) fun _ _ _ => rfl, e, e, e]
  exact ezHom_assoc R _ _ _ _ _ _ _ _ fun _ _ _ _ => rfl

section Exchange

/-- The sign of a shuffle with its factors exchanged. -/
theorem shuffleSign_compl {n p q : ℕ} (h : p + q = n) (S : Finset (Fin n)) (hS : S.card = p) :
    shuffleSign Sᶜ = (-1) ^ (p * q) * shuffleSign S := by
  have e : ((S ×ˢ Sᶜ).filter fun x => x.1 < x.2).card +
      ((Sᶜ ×ˢ S).filter fun x => x.1 < x.2).card = p * q := by
    rw [← hS, ← card_compl_shuffle h hS, ← Finset.card_product,
      ← Finset.card_filter_add_card_filter_not (s := S ×ˢ Sᶜ) fun x => x.1 < x.2]
    congr 1
    refine Finset.card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) fun _ _ => rfl
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_compl, Set.mem_ofPred_eq,
        Prod.fst_swap, Prod.snd_swap, not_lt] at hx ⊢
      exact ⟨hx.1.symm, hx.2.le⟩
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_compl, Set.mem_ofPred_eq,
        Prod.fst_swap, Prod.snd_swap, not_lt] at hx ⊢
      exact ⟨hx.1.symm, hx.2.lt_of_ne fun h => hx.1.2 (h ▸ hx.1.1)⟩
  rw [shuffleSign, shuffleSign, compl_compl, ← pow_add]
  exact EZ.negpow (by omega)

/-- The products are commutative up to the sign of Koszul. -/
theorem exchange {n p q : ℕ} (h : p + q = n) (h' : q + p = n) (σ : K _⦋p⦌) (τ : L _⦋q⦌) :
    ((SSet.chainComplexMap (β_ K L).hom (ModuleCat.of R R)).f n).hom (shuffleChain R h σ τ) =
      (-1 : ℤ) ^ (p * q) • shuffleChain R h' τ σ := by
  rw [shuffleChain, shuffleChain, map_sum, Finset.smul_sum]
  refine Finset.sum_nbij' (fun S => ⟨S.1ᶜ, card_compl_shuffle h S.2⟩)
    (fun S => ⟨S.1ᶜ, card_compl_shuffle h' S.2⟩) (fun _ _ => Finset.mem_univ _)
    (fun _ _ => Finset.mem_univ _) (fun S _ => Subtype.ext (compl_compl _))
    (fun S _ => Subtype.ext (compl_compl _)) fun S _ => ?_
  rw [map_zsmul, smul_smul, shuffleSign_compl h _ S.2, ← mul_assoc, ← pow_add,
    Even.neg_one_pow ⟨_, rfl⟩, one_mul]
  refine congrArg _ ((chainComplexMap_simplexChain R _ _).trans ?_)
  simp only [compl_compl]
  rfl

end Exchange

section Prism

variable {n p q : ℕ} (h : p + q = n)

/-- The top simplex of a standard simplex. -/
def top (p : ℕ) : (Δ[p] : SSet.{0}) _⦋p⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)

open Classical in
/-- The coefficient of a simplex in a chain. -/
def coefficient {K : SSet.{0}} (x : K _⦋n⦌) :
    (K.chainComplex (ModuleCat.of ℤ ℤ)).X n →ₗ[ℤ] ℤ :=
  chainLift ℤ fun y => if y = x then 1 else 0

/-- The number of steps in a set before a vertex. -/
def before (S : Finset (Fin n)) (k : Fin (n + 1)) : ℕ := (S.filter fun i => i.castSucc < k).card

theorem before_succ (S : Finset (Fin n)) (i : Fin n) :
    before S i.succ = before S i.castSucc + if i ∈ S then 1 else 0 := by
  have e : (S.filter fun j => j.castSucc < i.succ) =
      (S.filter fun j => j.castSucc < i.castSucc) ∪ S.filter fun j => j = i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_union, Fin.lt_def, Fin.val_castSucc, Fin.val_succ,
      Fin.ext_iff, ← and_or_left, Nat.lt_succ_iff_lt_or_eq]
  rw [before, before, e, Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun j _ hj e =>
    by simp [e] at hj), Finset.filter_eq']
  split_ifs <;> rfl

theorem before_add_before_compl (S : Finset (Fin n)) (k : Fin (n + 1)) :
    before S k + before Sᶜ k = k := by
  induction k using Fin.induction with
  | zero => simp [before]
  | succ i hi =>
    rw [before_succ, before_succ, Fin.val_succ, ← Fin.val_castSucc i, ← hi]
    by_cases h : i ∈ S
    · simp only [h, ↓reduceIte, Finset.mem_compl, not_true_eq_false, add_zero]
      omega
    · simp only [h, ↓reduceIte, add_zero, Finset.mem_compl, not_false_eq_true]
      omega

/-- The summand of a shuffle in the product of two top simplices. -/
def summand (S : {S : Finset (Fin n) // S.card = p}) : (Δ[p] ⊗ Δ[q] : SSet.{0}) _⦋n⦌ :=
  prodSimplex (Δ[p].map (climb S.1 S.2).op (top p))
    (Δ[q].map (climb S.1ᶜ (card_compl_shuffle h S.2)).op (top q))

theorem summand_injective : Function.Injective (summand h) := fun S T e => by
  have e' (k : Fin (n + 1)) : before S.1 k = before T.1 k :=
    congr((($e).1 k : ℕ))
  refine Subtype.ext (Finset.ext fun i => ?_)
  have := e' i.succ
  rw [before_succ, before_succ, e'] at this
  by_cases hS : i ∈ S.1 <;> by_cases hT : i ∈ T.1 <;> simp_all

theorem mem_range_summand (z : (Δ[p] ⊗ Δ[q] : SSet.{0}) _⦋n⦌) :
    z ∈ Set.range (summand h) ↔ z ∈ (Δ[p] ⊗ Δ[q] : SSet.{0}).nonDegenerate n := by
  rw [SSet.prodStdSimplex.nonDegenerate_max_dim_iff z h]
  constructor
  · rintro ⟨S, rfl⟩
    exact OrderHom.ext _ _ (funext fun k => Fin.ext (before_add_before_compl S.1 k))
  · intro e
    have e' (k : Fin (n + 1)) : (z.1 k : ℕ) + z.2 k = k := congr(($e k : ℕ))
    let S : Finset (Fin n) := Finset.univ.filter fun i => z.1 i.castSucc < z.1 i.succ
    have hS (k : Fin (n + 1)) : before S k = z.1 k := by
      induction k using Fin.induction with
      | zero =>
        have h0 : before S 0 = 0 := by simp [before]
        exact h0.trans (Nat.eq_zero_of_add_eq_zero_right (e' 0)).symm
      | succ i hi =>
        have h0 : i ∈ S ↔ (z.1 i.castSucc : ℕ) < z.1 i.succ := Finset.mem_filter_univ i
        have h1 : _ = (i : ℕ) := e' i.castSucc
        have h2 : _ = (i : ℕ) + 1 := e' i.succ
        have h3 : (z.1 i.castSucc : ℕ) ≤ z.1 i.succ :=
          SSet.stdSimplex.monotone_apply z.1 i.castSucc_le_succ
        have h4 : (z.2 i.castSucc : ℕ) ≤ z.2 i.succ :=
          SSet.stdSimplex.monotone_apply z.2 i.castSucc_le_succ
        rw [before_succ, hi]
        split_ifs with hm <;> rw [h0] at hm <;> omega
    have hn : S.card = p := by
      have h1 : before S (Fin.last n) = S.card :=
        congrArg _ (Finset.filter_true_of_mem fun i _ => i.castSucc_lt_last)
      have h2 : _ = n := e' (Fin.last n)
      have h3 := Nat.le_of_lt_succ (z.1 (Fin.last n)).2
      have h4 := Nat.le_of_lt_succ (z.2 (Fin.last n)).2
      rw [← h1, hS]
      omega
    refine ⟨⟨S, hn⟩, Prod.ext (SSet.stdSimplex.ext _ _ fun k => Fin.ext (hS k))
      (SSet.stdSimplex.ext _ _ fun k => Fin.ext ?_)⟩
    have h1 := before_add_before_compl S k
    have h2 := e' k
    rw [hS] at h1
    exact Nat.add_left_cancel (h1.trans h2.symm)

open Classical in
/-- The product of the top simplices of two standard simplices is the prism, cut into simplices:
each nondegenerate simplex of top dimension occurs once, with a sign, and no other does. -/
theorem abs_coefficient_prism (z : (Δ[p] ⊗ Δ[q] : SSet.{0}) _⦋n⦌) :
    |coefficient z (shuffleChain ℤ h (top p) (top q))| =
      if z ∈ (Δ[p] ⊗ Δ[q] : SSet.{0}).nonDegenerate n then 1 else 0 := by
  have e : coefficient z (shuffleChain ℤ h (top p) (top q)) =
      ∑ S, shuffleSign S.1 * if summand h S = z then 1 else 0 := by
    rw [shuffleChain, map_sum]
    exact Finset.sum_congr rfl fun S _ => (map_zsmul _ _ _).trans
      (congrArg _ (chainLift_simplexChain ℤ _ _))
  rw [e]
  split_ifs with hz
  · obtain ⟨S, rfl⟩ := (mem_range_summand h z).2 hz
    rw [Fintype.sum_eq_single S fun T hT => by rw [if_neg fun h' => hT (summand_injective h h'),
      mul_zero], if_pos rfl, mul_one, shuffleSign, abs_pow, abs_neg, abs_one, one_pow]
  · rw [Finset.sum_eq_zero fun S _ => by
      rw [if_neg fun h' => hz ((mem_range_summand h z).1 ⟨S, h'⟩), mul_zero], abs_zero]

end Prism

section Singular

/-- Two singular simplices as one of the product of the spaces. -/
def singularProd (X Y : TopCat.{u}) :
    TopCat.toSSet.obj X ⊗ TopCat.toSSet.obj Y ⟶ TopCat.toSSet.obj (TopCat.of (X × Y)) where
  app n := ↾fun x => TopCat.prodSimplex (n := n.unop.len) x.1 x.2

/-- The shuffle map of singular chains, on two simplices. -/
theorem pairing_singular (X Y : TopCat.{u}) {n p q : ℕ} (h : p + q = n)
    (σ : (TopCat.toSSet.obj X) _⦋p⦌) (τ : (TopCat.toSSet.obj Y) _⦋q⦌) :
    pairing (ChainFactorization.EilenbergZilber.shuffleMap R X Y) h (TopCat.simplexChain R σ)
        (TopCat.simplexChain R τ) =
      ((SSet.chainComplexMap (singularProd X Y) (ModuleCat.of R R)).f n).hom
        (shuffleChain R h σ τ) :=
  (congrArg (pairing · h (simplexChain R σ) (simplexChain R τ))
    (shuffleMap_comp R (singularProd X Y) _ (fun _ _ _ => rfl) fun _ _ _ => rfl).symm).trans
      (congrArg _ (pairing_shuffleMap R h σ τ))

/-- **Eilenberg–Zilber.**  For the singular simplices of two spaces the products are the values of
a natural chain map that takes two points to their pair, and so of one that computes the cross
product in homology. -/
theorem exists_tensorToProdChainMap :
    ∃ B : TopCat.TensorToProdChainMap R, ∀ (X Y : TopCat.{u}) {n p q : ℕ} (h : p + q = n)
      (σ : (TopCat.toSSet.obj X) _⦋p⦌) (τ : (TopCat.toSSet.obj Y) _⦋q⦌),
      pairing (B.app X Y) h (TopCat.simplexChain R σ) (TopCat.simplexChain R τ) =
        ((SSet.chainComplexMap (singularProd X Y) (ModuleCat.of R R)).f n).hom
          (shuffleChain R h σ τ) :=
  ⟨{ app := ChainFactorization.EilenbergZilber.shuffleMap R
     naturality f g := (ezHom_natural R _ (fun _ _ _ => rfl) _ (fun _ _ _ => rfl)
      (TopCat.toSSet.map f) (TopCat.toSSet.map g)
      (TopCat.toSSet.map (TopCat.ofHom (f.hom.prodMap g.hom))) fun _ _ _ => rfl).symm
     app_zero X Y σ τ := (pairing_singular R X Y rfl σ τ).trans
      ((congrArg _ (vertex_left R σ τ)).trans ((chainComplexMap_simplexChain R _ _).trans (by
        rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
          CategoryTheory.Functor.map_id]
        rfl))) }, pairing_singular R⟩

end Singular

end StatementNotions.ShuffleChainSanity

end
