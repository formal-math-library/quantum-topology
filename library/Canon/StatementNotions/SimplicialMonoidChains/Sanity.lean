import Canon.StatementNotions.SimplicialMonoidChains
import Canon.ChainFactorization.ChainAlgebra
import Canon.Lemmas.Supplements.ChainAlgebra.NormalizedChains
import Canon.Lemmas.StatementNotions.ChainPairing.Swap
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Tests for the chain algebra of a simplicial monoid

* All simplices are generators, degenerate ones included.  Modulo the degenerate simplices the
  chains still form an algebra, the one of normalised chains, with the same homology.
* Vertices multiply as elements of the monoid of vertices, in that order, and the vertex `1` is
  the unit; so the chains of degree zero are the monoid algebra of the vertices.
* The product of two edges is the difference of the two triangles of a square.
* A map of simplicial monoids sends the chain of a simplex to that of its image.
* If two vertices do not commute, the algebra does not.
* If the simplices multiply in the other order, then the chains form the opposite algebra.
* Self-homeomorphisms of a space, the vertices of the simplicial monoid of their families, multiply
  by composition: the right factor acts first, and in the opposite algebra the left one.
* For the singular simplices of a topological monoid this is the algebra of singular chains with
  the Pontryagin product.
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite
open ChainFactorization hiding chainAlgebra
open ChainFactorization.EilenbergZilber FieldTheoryResults.BlobAction

universe u

namespace StatementNotions.SimplicialMonoidChainsSanity

open SimplicialMonoid ChainPairing

variable (R : Type) [CommRing R] {E : SimplicialObject MonCat.{0}}

/-- The chain of a simplex of a simplicial monoid. -/
def chain {n : ℕ} (σ : E _⦋n⦌) : ((chainAlgebra R).obj E).X.X n :=
  simplexChain R (K := simplices.obj E) (ULift.up σ)

variable {R} in
/-- The product of two homogeneous chains. -/
def mul {p q n : ℕ} (h : p + q = n) (x : ((chainAlgebra R).obj E).X.X p)
    (y : ((chainAlgebra R).obj E).X.X q) : ((chainAlgebra R).obj E).X.X n :=
  pairing (MonObj.mul (X := ((chainAlgebra R).obj E).X)) h x y

/-- The simplices, degenerate ones included, form a basis of the chains, as the singular simplices
of a space form a basis of its singular chains. -/
theorem exists_basis (n : ℕ) :
    ∃ b : Module.Basis (E _⦋n⦌) R (((chainAlgebra R).obj E).X.X n), ∀ σ, b σ = chain R σ := by
  let f : (E _⦋n⦌ →₀ R) →ₗ[R] ((chainAlgebra R).obj E).X.X n :=
    Finsupp.linearCombination R (chain R)
  let g : ((chainAlgebra R).obj E).X.X n →ₗ[R] (E _⦋n⦌ →₀ R) :=
    chainLift R fun σ => Finsupp.single σ.down 1
  have hf : ∀ σ, f (Finsupp.single σ 1) = chain R σ := fun σ => by simp [f]
  have hg : ∀ σ, g (chain R σ) = Finsupp.single σ 1 := fun σ => chainLift_simplexChain R _ _
  exact ⟨.ofRepr (.ofLinearMap g f (Finsupp.lhom_ext' fun σ => LinearMap.ext_ring
    ((congrArg g (hf σ)).trans (hg σ))) (chain_ext R fun σ => (congrArg f (hg σ.down)).trans
      (hf σ.down))), hf⟩

/-- **Normalised chains.**  Modulo the degenerate simplices the chains form an algebra too, and the
projection to it is a quasi-isomorphism of algebras. -/
theorem exists_normalised (E : SimplicialObject MonCat.{0}) :
    ∃ (N : Mon (ChainComplex (ModuleCat R) ℕ)) (π : (chainAlgebra R).obj E ⟶ N),
      N.X = (simplices.obj E).normalizedChainComplex (ModuleCat.of R R) ∧ QuasiIso π.hom ∧
        ∀ (n : ℕ) (i : Fin (n + 1)) (σ : E _⦋n⦌),
          (π.hom.f (n + 1)).hom (chain R (E.σ i σ)) = 0 :=
  ⟨_, (Supplements.ChainAlgebra.toNormalizedChainAlgebra R).app E, rfl,
    Supplements.ChainAlgebra.quasiIso_toNormalizedChainAlgebra R E, fun _ i σ =>
      Supplements.ChainAlgebra.toNormalizedChainAlgebra_degenerate R
        ((simplices.obj E).σ_mem_degenerate i (ULift.up σ))⟩

/-- The boundary of an edge is its end less its start. -/
theorem d_edge (σ : E _⦋1⦌) :
    (((chainAlgebra R).obj E).X.d 1 0).hom (chain R σ) =
      chain R (E.δ 0 σ) - chain R (E.δ 1 σ) := by
  refine (d_simplexChain R _).trans ?_
  rw [Fin.sum_univ_two, sub_eq_add_neg]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul]
  rfl

/-- The product of two simplices, by shuffles. -/
theorem mul_chain {p q n : ℕ} (h : p + q = n) (σ : E _⦋p⦌) (τ : E _⦋q⦌) :
    mul h (chain R σ) (chain R τ) = ∑ S ∈ (Finset.range n).powersetCard p, EZ.sgn p S •
      chain R (E.map (gop n p (EZ.lv S) (EZ.lv_mono S)).op σ *
        E.map (gop n q (fun x => x - EZ.lv S x) (EZ.bmono S)).op τ) :=
  (congrArg (pairing · h _ _) (pontryaginProduct_eq R E)).trans
    (pairing_ezHom R _ (fun θ => simplices_map_mul E θ.op) _ _ _)

/-- The product of two vertices is the vertex at their product, in this order. -/
theorem vertices_multiply (σ τ : E _⦋0⦌) :
    mul (n := 0) rfl (chain R σ) (chain R τ) = chain R (σ * τ) := by
  rw [mul_chain, Finset.powersetCard_zero, Finset.sum_singleton]
  simp only [EZ.sgn, Finset.sum_empty, Finset.range_zero, add_zero, pow_zero, one_smul]
  rw [show gop 0 0 (EZ.lv ∅) (EZ.lv_mono ∅) = 𝟙 _ from Subsingleton.elim _ _,
    show gop 0 0 (fun x => x - EZ.lv ∅ x) (EZ.bmono ∅) = 𝟙 _ from Subsingleton.elim _ _]
  simp

/-- The vertex `1` is a left unit on every simplex. -/
theorem one_mul_chain {n : ℕ} (σ : E _⦋n⦌) :
    mul (zero_add n) (chain R 1) (chain R σ) = chain R σ := by
  rw [mul_chain, Finset.powersetCard_zero, Finset.sum_singleton]
  simp only [EZ.sgn, Finset.sum_empty, Finset.range_zero, add_zero, pow_zero, one_smul, map_one,
    one_mul]
  rw [gop_ext (EZ.bmono ∅) monotone_id (fun x _ => by simp [EZ.lv]), show
    gop n n id monotone_id = 𝟙 _ from gop_id n]
  simp

/-- The product of two edges is the difference of two triangles. -/
theorem edges_multiply (σ τ : E _⦋1⦌) :
    mul (n := 2) rfl (chain R σ) (chain R τ) =
      chain R (E.σ 1 σ * E.σ 0 τ) - chain R (E.σ 0 σ * E.σ 1 τ) := by
  rw [mul_chain, show (Finset.range 2).powersetCard 1 = {{0}, {1}} by decide,
    Finset.sum_pair (by decide)]
  have h0 : EZ.sgn 1 ({0} : Finset ℕ) = 1 := by simp [EZ.sgn]
  have h1 : EZ.sgn 1 ({1} : Finset ℕ) = -1 := by simp [EZ.sgn]
  have e : ∀ (f : ℕ → ℕ) (hf : Monotone f) (i : Fin 2),
      (∀ x : Fin 3, gop 2 1 f hf x = SimplexCategory.σ i x) →
        gop 2 1 f hf = SimplexCategory.σ i :=
    fun f hf i h => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h))
  rw [h0, h1, one_smul, neg_one_smul, ← sub_eq_add_neg, e _ (EZ.lv_mono {0}) 1 (by decide),
    e _ (EZ.bmono {0}) 0 (by decide), e _ (EZ.lv_mono {1}) 0 (by decide),
    e _ (EZ.bmono {1}) 1 (by decide)]
  rfl

/-- A map of simplicial monoids sends the chain of a simplex to that of its image. -/
theorem map_chain {E' : SimplicialObject MonCat.{0}} (φ : E ⟶ E') {n : ℕ} (σ : E _⦋n⦌) :
    (((chainAlgebra R).map φ).hom.f n).hom (chain R σ) = chain R (φ.app _ σ) :=
  chainComplexMap_simplexChain R _ _

/-- The chains of degree zero are the monoid algebra of the vertices. -/
theorem exists_equiv_monoidAlgebra :
    ∃ e : MonoidAlgebra R (E _⦋0⦌) ≃ₗ[R] ((chainAlgebra R).obj E).X.X 0,
      (∀ σ, e (MonoidAlgebra.single σ 1) = chain R σ) ∧
        ∀ x y, e (x * y) = mul (add_zero 0) (e x) (e y) := by
  let f : MonoidAlgebra R (E _⦋0⦌) →ₗ[R] ((chainAlgebra R).obj E).X.X 0 :=
    Finsupp.linearCombination R (chain R) ∘ₗ (MonoidAlgebra.coeffLinearEquiv R).toLinearMap
  let g : ((chainAlgebra R).obj E).X.X 0 →ₗ[R] MonoidAlgebra R (E _⦋0⦌) :=
    chainLift R fun σ => MonoidAlgebra.single σ.down 1
  have hf : ∀ σ, f (MonoidAlgebra.single σ 1) = chain R σ := fun σ => by
    simp [f]
  have hg : ∀ σ, g (chain R σ) = MonoidAlgebra.single σ 1 := fun σ =>
    chainLift_simplexChain R _ _
  refine ⟨.ofLinearMap f g (chain_ext R fun σ => (congrArg f (hg σ.down)).trans (hf σ.down))
    (MonoidAlgebra.lhom_ext' fun σ => LinearMap.ext_ring ((congrArg g (hf σ)).trans (hg σ))),
    hf, fun x y => ?_⟩
  have e : (LinearMap.mul R (MonoidAlgebra R (E _⦋0⦌))).compr₂ f =
      (pairing (MonObj.mul (X := ((chainAlgebra R).obj E).X)) (add_zero 0)).compl₁₂ f f := by
    refine MonoidAlgebra.lhom_ext' fun σ => LinearMap.ext_ring (MonoidAlgebra.lhom_ext' fun τ =>
      LinearMap.ext_ring ?_)
    refine (congrArg f (MonoidAlgebra.single_mul_single ..)).trans ?_
    rw [one_mul, hf, ← vertices_multiply]
    exact (congrArg₂ (mul (add_zero 0)) (hf σ) (hf τ)).symm
  exact congr($e x y)

/-- If two vertices do not commute, the algebra does not. -/
theorem not_comm (σ τ : E _⦋0⦌) (h : σ * τ ≠ τ * σ) :
    mul (n := 0) rfl (chain ℤ σ) (chain ℤ τ) ≠ mul (n := 0) rfl (chain ℤ τ) (chain ℤ σ) := by
  classical
  rw [vertices_multiply, vertices_multiply]
  intro e
  have e' := congrArg (chainLift ℤ (K := simplices.obj E) (n := 0)
    fun ρ => if ρ.down = σ * τ then (1 : ℤ) else 0) e
  erw [chainLift_simplexChain, chainLift_simplexChain] at e'
  simp [h.symm] at e'

section Opposite

/-- The simplicial monoid with the products in the other order. -/
def opposite (E : SimplicialObject MonCat.{0}) : SimplicialObject MonCat.{0} where
  obj n := MonCat.of (E.obj n)ᵐᵒᵖ
  map θ := MonCat.ofHom (MonoidHom.op (E.map θ).hom)
  map_id n := MonCat.ext fun σ => by simp
  map_comp θ φ := MonCat.ext fun σ => by simp

/-- The complement of a set of steps has the same shuffle sign, up to `(-1)^(pq)`. -/
theorem sgn_compl {p q n : ℕ} (h : p + q = n) {S : Finset ℕ}
    (hS : S ∈ (Finset.range n).powersetCard p) :
    EZ.sgn p S = (-1) ^ (p * q) * EZ.sgn q (Finset.range n \ S) := by
  subst h
  have h := Finset.sum_sdiff (f := fun x => x) (Finset.mem_powersetCard.1 hS).1
  have e (m : ℕ) : 2 * ∑ x ∈ Finset.range m, x + m = m * m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ← add_assoc, add_right_comm _ (2 * m), ih]
      ring
  have en := e (p + q)
  rw [show (p + q) * (p + q) = p * p + 2 * (p * q) + q * q by ring] at en
  have ep := e p
  have eq := e q
  rw [EZ.sgn, EZ.sgn, ← pow_add]
  exact EZ.negpow (by omega)

/-- **The other order.**  If the simplices multiply in the other order, then the chains form the
opposite algebra, with the sign of Koszul. -/
theorem exists_iso_opposite (E : SimplicialObject MonCat.{0}) :
    ∃ u : ((chainAlgebra R).obj (opposite E)).X ≅ ((chainAlgebra R).obj E).X,
      (∀ {n : ℕ} (σ : E _⦋n⦌),
        (u.hom.f n).hom (chain R (E := opposite E) (MulOpposite.op σ)) = chain R σ) ∧
      MonObj.mul ≫ u.hom = (u.hom ⊗ₘ u.hom) ≫ swap _ _ ≫ MonObj.mul := by
  let i : simplices.obj (opposite E) ≅ simplices.obj E :=
    NatIso.ofComponents fun n =>
      (Equiv.ulift.trans (MulOpposite.opEquiv.symm.trans Equiv.ulift.symm)).toIso
  let u : ((chainAlgebra R).obj (opposite E)).X ≅ ((chainAlgebra R).obj E).X :=
    ((SSet.chainComplexFunctor _).obj (ModuleCat.of R R)).mapIso i
  have hu {n : ℕ} (σ : E _⦋n⦌) :
      (u.hom.f n).hom (chain R (E := opposite E) (MulOpposite.op σ)) = chain R σ :=
    chainComplexMap_simplexChain R i.hom _
  refine ⟨u, hu, pairing_ext fun {p q n} h x y => ?_⟩
  rw [pairing_comp, pairing_tensorHom, pairing_swap _ h ((add_comm q p).trans h)]
  have e : (pairing (MonObj.mul (X := ((chainAlgebra R).obj (opposite E)).X)) h).compr₂
      (u.hom.f n).hom = ((-1 : R) ^ (p * q) • (pairing (MonObj.mul
        (X := ((chainAlgebra R).obj E).X)) ((add_comm q p).trans h)).flip).compl₁₂
          (u.hom.f p).hom (u.hom.f q).hom := by
    refine chain_ext R fun a => chain_ext R fun b => ?_
    refine ((congrArg (u.hom.f n).hom (mul_chain R h a.down b.down)).trans
      (map_sum (u.hom.f n).hom _ _)).trans ?_
    refine Eq.trans ?_ (congrArg ((-1 : R) ^ (p * q) • ·)
      ((congrArg₂ (fun x y => mul ((add_comm q p).trans h) y x) (hu a.down.unop)
        (hu b.down.unop)).trans (mul_chain R _ b.down.unop a.down.unop))).symm
    refine Eq.trans ?_ Finset.smul_sum.symm
    have hc {p q : ℕ} (h : p + q = n) {S : Finset ℕ} (hS : S ∈ (Finset.range n).powersetCard p) :
        Finset.range n \ S ∈ (Finset.range n).powersetCard q := by
      obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.1 hS
      rw [Finset.mem_powersetCard, Finset.card_sdiff_of_subset h1, Finset.card_range]
      exact ⟨Finset.sdiff_subset, by omega⟩
    refine Finset.sum_nbij' (Finset.range n \ ·) (Finset.range n \ ·) (fun S hS => hc h hS)
      (fun S hS => hc ((add_comm q p).trans h) hS)
      (fun S hS => Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.1 hS).1)
      (fun S hS => Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.1 hS).1) fun S hS => ?_
    refine (map_zsmul (u.hom.f n).hom _ _).trans ?_
    have hl := gop_ext (EZ.bmono S) (EZ.lv_mono (Finset.range n \ S)) (m := n) (k := q)
      fun x hx => by have := EZ.lv_compl S x hx; omega
    have hb := gop_ext (EZ.lv_mono S) (EZ.bmono (Finset.range n \ S)) (m := n) (k := p)
      fun x hx => by have := EZ.lv_compl S x hx; omega
    refine (congrArg (EZ.sgn p S • ·) (hu (E.map (gop n q _ (EZ.bmono S)).op b.down.unop *
      E.map (gop n p _ (EZ.lv_mono S)).op a.down.unop))).trans ?_
    rw [hl, hb, sgn_compl h hS, mul_smul]
    simp [← Int.cast_smul_eq_zsmul R]
  exact congr($e x y)

end Opposite

section Homeomorphisms

variable (X : Type) [TopologicalSpace X]

/-- The simplicial monoid of families of self-homeomorphisms of a space. -/
def homeomorphisms : SimplicialObject MonCat.{0} where
  obj n := MonCat.of ({
    carrier := {F | Continuous (fun p : _ × X => F p.1 p.2) ∧
      Continuous fun p : _ × X => (F p.1).symm p.2}
    one_mem' := ⟨continuous_snd, continuous_snd⟩
    mul_mem' := fun hF hG => ⟨hF.1.comp (continuous_fst.prodMk hG.1),
      hG.2.comp (continuous_fst.prodMk hF.2)⟩ :
    Submonoid (SimplexCategory.toTop₀.obj n.unop → X ≃ₜ X)})
  map θ := MonCat.ofHom
    { toFun F := ⟨fun s => F.1 (SimplexCategory.toTop₀.map θ.unop s),
        have h := (SimplexCategory.toTop₀.map θ.unop).hom.continuous.prodMap continuous_id
        ⟨F.2.1.comp h, F.2.2.comp h⟩⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  map_id n := MonCat.ext fun F => Subtype.ext (funext fun s => congrArg F.1
    (ConcreteCategory.congr_hom (SimplexCategory.toTop₀.map_id n.unop) s))
  map_comp θ φ := MonCat.ext fun F => Subtype.ext (funext fun s => congrArg F.1
    (ConcreteCategory.congr_hom (SimplexCategory.toTop₀.map_comp φ.unop θ.unop) s))

variable {X}

/-- A self-homeomorphism, as a vertex. -/
def vertex (f : X ≃ₜ X) : (homeomorphisms X) _⦋0⦌ :=
  ⟨fun _ => f, f.continuous.comp continuous_snd, f.symm.continuous.comp continuous_snd⟩

/-- Self-homeomorphisms multiply by composition, and the right factor acts first. -/
theorem homeomorphisms_compose (f g : X ≃ₜ X) :
    mul (n := 0) rfl (chain R (vertex f)) (chain R (vertex g)) = chain R (vertex (g.trans f)) :=
  vertices_multiply R _ _

/-- In the opposite algebra the left factor acts first, as it does when chains on `Homeo(X → Y)` and
on `Homeo(Y → Z)`, in this order, are composed to chains on `Homeo(X → Z)`. -/
theorem homeomorphisms_compose_opposite (f g : X ≃ₜ X) :
    mul (n := 0) rfl (chain R (E := opposite (homeomorphisms X)) (MulOpposite.op (vertex f)))
        (chain R (E := opposite (homeomorphisms X)) (MulOpposite.op (vertex g))) =
      chain R (E := opposite (homeomorphisms X)) (MulOpposite.op (vertex (f.trans g))) :=
  vertices_multiply R _ _

end Homeomorphisms

section Singular

variable (G : Type) [TopologicalSpace G] [Monoid G] [ContinuousMul G]

/-- The pointwise product of singular simplices of a topological monoid. -/
abbrev singularMonoid (n : SimplexCategoryᵒᵖ) :
    Monoid ((TopCat.toSSet.obj (TopCat.of G)).obj n) where
  mul := simplexMul (n := n.unop.len)
  one := oneSimplex G n.unop.len
  mul_assoc := simplexMul_assoc
  one_mul := oneSimplex_simplexMul
  mul_one := simplexMul_oneSimplex

attribute [local instance] singularMonoid

/-- The simplicial monoid of singular simplices of a topological monoid. -/
def singular : SimplicialObject MonCat.{0} where
  obj n := MonCat.of ((TopCat.toSSet.obj (TopCat.of G)).obj n)
  map {m n} θ := MonCat.ofHom
    { toFun := (TopCat.toSSet.obj (TopCat.of G)).map θ
      map_one' := rfl
      map_mul' _ _ := rfl }

/-- For the singular simplices of a topological monoid the chain algebra is the algebra of
singular chains with the Pontryagin product. -/
theorem singular_iso : Nonempty ((chainAlgebra R).obj (singular G) ≅
    ChainFactorization.chainAlgebra R G) := by
  let u : simplices.obj (singular G) ≅ TopCat.toSSet.obj (TopCat.of G) :=
    NatIso.ofComponents fun n => Equiv.ulift.toIso
  refine ⟨Mon.mkIso (((SSet.chainComplexFunctor _).obj (ModuleCat.of R R)).mapIso u) ?_ ?_⟩
  · exact (unitHom_comp _ _).trans (congrArg unitHom (chainComplexMap_simplexChain R u.hom _))
  · refine pairing_ext fun {p q n} h x y => ?_
    rw [pairing_comp, pairing_tensorHom]
    let c := SSet.chainComplexMap u.hom (ModuleCat.of R R)
    have e : (pairing (MonObj.mul (X := ((chainAlgebra R).obj (singular G)).X)) h).compr₂
        (c.f n).hom = (pairing (MonObj.mul (X := (ChainFactorization.chainAlgebra R G).X))
          h).compl₁₂ (c.f p).hom (c.f q).hom := by
      refine chain_ext R fun a => chain_ext R fun b => ?_
      refine ((congrArg (c.f n).hom (mul_chain R h a.down b.down)).trans
        (map_sum (c.f n).hom _ _)).trans ?_
      refine Eq.trans ?_ ((congrArg₂
        (fun x y => pairing (ChainFactorization.shuffleProduct R G) h x y)
          (chainComplexMap_simplexChain R u.hom a) (chainComplexMap_simplexChain R u.hom b)).trans
            (shuffleProduct_apply R h a.down b.down)).symm
      exact Finset.sum_congr rfl fun S _ => (map_zsmul (c.f n).hom _ _).trans
        (congrArg _ (chainComplexMap_simplexChain R u.hom _))
    exact congr($e x y)

end Singular

end StatementNotions.SimplicialMonoidChainsSanity

end
