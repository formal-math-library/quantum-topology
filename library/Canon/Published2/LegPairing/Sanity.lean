import Canon.FiniteTypeFoundations.JacobiCategory.Gluing
import Canon.Jacobi.BaseChange
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GlueExpStrut
import Canon.Lemmas.Links2.ContractPairs
import Canon.Lemmas.Links2.NegativeIntegral.Circles
import Canon.Lemmas.StatementNotions.AxelrodSinger.GraphCounting
import Canon.Published2.JacobiDiagram.GlueLegs
import Canon.Published2.LegPairing
import Canon.Published2.NegativeIntegral

/-!
# Tests for the gluing of legs

Struts and tripods are fused, and the results are compared with the expected graphs: two tripods
glued along one leg form a tree, two struts glued at both ends form a circle, and a strut glued to a
leg renames it. The space is the direct sum of its parts of given internal degree.

The pairing of graphs with marked legs is the sum of the fusions that respect the marks. A strut
with two equal marks has the pairing `2 δ` with itself, as there are two ways of gluing. The pairing
with a product of struts is the formal integral in negative dimension, which the source defines in
this way.

The operations are compared with those that the library has for other sources, where the legs have
one colour or circles count as zero.
-/

noncomputable section

namespace Published2.LegPairing.Sanity

open Jacobi FiniteTypeFoundations

variable (R : Type*) [CommRing R]

/-! ### Fusion -/

/-- The graph without trivalent vertices in which an edge joins every leg `l` to the leg `f l`. -/
def struts {L : Type*} [Finite L] (f : L → L) (hf : ∀ l, f (f l) = l) (hf' : ∀ l, f l ≠ l) :
    Diagram (Fin 0) L where
  pair := Function.Involutive.toPerm (Sum.map id f) (by
    rintro (x | l)
    · rfl
    · exact congrArg Sum.inr (hf l))
  pair_pair := by
    rintro (x | l)
    · rfl
    · exact congrArg Sum.inr (hf l)
  pair_ne := by
    rintro (⟨v, _⟩ | l) h
    · exact v.elim0
    · exact hf' l (Sum.inr_injective h)

/-- Twin. The fusion of the classes of two graphs is the class of the two graphs glued along their
shared legs, times `δ` for every circle. -/
theorem fuse_cls {V W A L M : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype A] [DecidableEq A] [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M] (δ : R)
    (D : Diagram V (A ⊕ L)) (E : Diagram W (A ⊕ M)) :
    fuse R δ (D.cls R) (E.cls R) =
      δ ^ (D.sum E).glueLoops (JacobiDiagram.exchangeShared A L M) •
        (JacobiDiagram.glueLegs D E).cls R := by
  rw [fuse, LinearMap.compr₂_apply, LinearMap.comp_apply, Space.union_cls_cls, Space.contract_cls,
    map_smul, Space.relabelLegs_cls]
  rfl

/-- The tripod whose leg `2` is to be glued, with two free legs `0` and `1`. -/
def fork : Diagram (Fin 1) (Fin 1 ⊕ Fin 2) :=
  Diagram.tripod.relabelLegs (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin 2) (Fin 1)))

/-- The edges of the tree with two vertices: the legs of the first kind hang at the first vertex,
those of the second kind at the second, and an edge joins the half-edges `2` of the vertices. -/
def treeFun : HalfEdge (Fin 1 ⊕ Fin 1) (Fin 2 ⊕ Fin 2) → HalfEdge (Fin 1 ⊕ Fin 1) (Fin 2 ⊕ Fin 2)
  | Sum.inl (Sum.inl _, i) => if h : i.1 < 2 then Sum.inr (Sum.inl ⟨i, h⟩) else
      Sum.inl (Sum.inr 0, 2)
  | Sum.inl (Sum.inr _, i) => if h : i.1 < 2 then Sum.inr (Sum.inr ⟨i, h⟩) else
      Sum.inl (Sum.inl 0, 2)
  | Sum.inr (Sum.inl i) => Sum.inl (Sum.inl 0, i.castSucc)
  | Sum.inr (Sum.inr i) => Sum.inl (Sum.inr 0, i.castSucc)

theorem treeFun_treeFun : ∀ x, treeFun (treeFun x) = x := by decide

/-- The tree with two vertices and four legs. -/
def tree : Diagram (Fin 1 ⊕ Fin 1) (Fin 2 ⊕ Fin 2) where
  pair := Function.Involutive.toPerm treeFun treeFun_treeFun
  pair_pair := treeFun_treeFun
  pair_ne := by decide

/-- Value. Two tripods glued along one leg form the tree with two vertices and four legs; the free
legs of each tripod stay at its vertex. -/
theorem fuse_fork (δ : R) : fuse R δ (fork.cls R) (fork.cls R) = tree.cls R := by
  have h : (fork.sum fork).glueLoops
    (JacobiDiagram.exchangeShared (Fin 1) (Fin 2) (Fin 2)) = 0 := by decide
  rw [fuse_cls, h, pow_zero, one_smul]
  congr 1
  apply Diagram.ext
  decide

/-- Value. To glue a strut to a leg of a tripod only gives that leg the name of the other end of the
strut. -/
theorem fuse_strut (δ : R) :
    fuse R δ ((struts (L := Fin 1 ⊕ Fin 1) Sum.swap (by decide) (by decide)).cls R) (fork.cls R) =
      fork.cls R := by
  have h : ((struts (L := Fin 1 ⊕ Fin 1) Sum.swap (by decide) (by decide)).sum fork).glueLoops
    (JacobiDiagram.exchangeShared (Fin 1) (Fin 1) (Fin 2)) = 0 := by decide
  rw [fuse_cls, h, pow_zero, one_smul, ← Diagram.cls_relabel fork (Equiv.emptySum (Fin 0) _).symm]
  congr 1
  apply Diagram.ext
  decide

/-- Value. Two struts that are glued at both ends form a circle, which counts as `δ`. -/
theorem fuse_strut_strut (δ : R) :
    Space.relabelLegs R (Equiv.emptySum Empty Empty) (fuse R δ
      ((struts (L := Fin 2 ⊕ Empty) (Sum.map ![1, 0] id) (by decide) (by decide)).cls R)
      ((struts (L := Fin 2 ⊕ Empty) (Sum.map ![1, 0] id) (by decide) (by decide)).cls R)) =
        δ • 1 := by
  have h : ((struts (L := Fin 2 ⊕ Empty) (Sum.map ![1, 0] id) (by decide) (by decide)).sum
    (struts (L := Fin 2 ⊕ Empty) (Sum.map ![1, 0] id) (by decide) (by decide))).glueLoops
      (JacobiDiagram.exchangeShared (Fin 2) Empty Empty) = 1 := by decide
  rw [fuse, LinearMap.compr₂_apply, LinearMap.comp_apply, Space.union_cls_cls,
    LMO.relabelLegs_relabelLegs, NegativeIntegral.contract_of_isEmpty, h, pow_one]

/-! ### The pairing of graphs with marked legs -/

section Pairing

variable {L M V W X : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M] [Fintype V]
  [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The sum of all ways of gluing has one term for every bijection that respects the marks. -/
theorem glueMarked_apply (δ : R) (c : L → X) (d : M → X)
    [Fintype {φ : L ≃ M // ∀ l, d (φ l) = c l}] (x : Space R L) (y : Space R M) :
    glueMarked R δ c d x y = ∑ φ : {φ : L ≃ M // ∀ l, d (φ l) = c l},
      Space.relabelLegs R (Equiv.equivEmpty _)
        (Space.contract R δ (pairLegs φ.1) (pairLegs_pairLegs φ.1) (Space.union R x y)) := by
  rw [glueMarked, LinearMap.sum_apply, LinearMap.sum_apply]
  exact Finset.sum_congr (by congr!) fun φ _ => rfl

/-- Value. The pairing of two graphs is the sum, over the bijections of their legs that respect the
marks, of the graphs glued along these bijections, times `δ` for every circle. -/
theorem pairing_of_of (δ : R) (G : Diagram V L) (H : Diagram W M) (c : L → X) (d : M → X)
    [Fintype {φ : L ≃ M // ∀ l, d (φ l) = c l}] :
    pairing R δ (DiagramSpace.of R G c) (DiagramSpace.of R H d) =
      ∑ φ : {φ : L ≃ M // ∀ l, d (φ l) = c l}, δ ^ (G.sum H).glueLoops (pairLegs φ.1) •
        (((G.sum H).glue (pairLegs φ.1)
          ((G.sum H).glueValid_of_involutive (pairLegs_pairLegs φ.1))).relabelLegs
            (Equiv.equivEmpty _)).cls R := by
  rw [← DiagramSpace.ofSpace_cls, ← DiagramSpace.ofSpace_cls, pairing_ofSpace, glueMarked_apply]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Space.union_cls_cls, Space.contract_cls, map_smul, Space.relabelLegs_cls]

omit [DecidableEq L] [DecidableEq M] [DecidableEq V] [DecidableEq W] in
/-- Value. The pairing of two graphs is zero when the numbers of their legs with some mark `x`
differ. -/
theorem pairing_eq_zero (δ : R) (G : Diagram V L) (H : Diagram W M) (c : L → X) (d : M → X) (x : X)
    (h : Nat.card {l // c l = x} ≠ Nat.card {m // d m = x}) :
    pairing R δ (DiagramSpace.of R G c) (DiagramSpace.of R H d) = 0 := by
  classical
  have : IsEmpty {φ : L ≃ M // ∀ l, d (φ l) = c l} :=
    ⟨fun φ => h (Nat.card_congr (φ.1.subtypeEquiv fun l => by rw [φ.2 l]))⟩
  rw [pairing_of_of, Finset.univ_eq_empty, Finset.sum_empty]

/-- Property. The pairing is symmetric. -/
theorem pairing_comm (δ : R) (x y : DiagramSpace R X) : pairing R δ x y = pairing R δ y x := by
  classical
  refine LinearMap.congr_fun₂ (f := pairing R δ) (g := (pairing R δ).flip)
    (DiagramSpace.hom_ext fun n L _ _ G c => DiagramSpace.hom_ext fun m M _ _ H d => ?_) x y
  rw [LinearMap.flip_apply, ← DiagramSpace.ofSpace_of, ← DiagramSpace.ofSpace_of, pairing_ofSpace,
    pairing_ofSpace, glueMarked_apply, glueMarked_apply]
  refine Fintype.sum_equiv ((Equiv.symmEquiv L M).subtypeEquiv fun φ => ?_) _ _ fun φ => ?_
  · rw [← φ.forall_congr_right]
    simp [eq_comm]
  · rw [← Space.union_comm R (Space.of R m H), Space.contract_relabelLegs R δ (Equiv.sumComm M L)
      (pairLegs_pairLegs φ.1.symm) _ (by rintro (l | m) <;> simp [pairLegs]),
      LMO.relabelLegs_relabelLegs]
    exact LinearMap.congr_fun (Space.relabelLegs_eq_of_isEmpty _ _) _

/-- Property. The pairing is the sum of the fusions of the two graphs over all ways of giving common
names to their legs that respect the marks. -/
theorem pairing_eq_sum_fuse (δ : R) (c : L → X) (d : M → X)
    [Fintype {φ : L ≃ M // ∀ l, d (φ l) = c l}] (x : Space R L) (y : Space R M) :
    pairing R δ (DiagramSpace.ofSpace R c x) (DiagramSpace.ofSpace R d y) =
      ∑ φ : {φ : L ≃ M // ∀ l, d (φ l) = c l}, Space.relabelLegs R (Equiv.emptySum Empty Empty)
        (fuse R δ (Space.relabelLegs R (φ.1.trans (Equiv.sumEmpty M Empty).symm) x)
          (Space.relabelLegs R (Equiv.sumEmpty M Empty).symm y)) := by
  rw [pairing_ofSpace, glueMarked_apply]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [fuse, LinearMap.compr₂_apply, LinearMap.comp_apply, Space.union_relabelLegs,
    Space.contract_relabelLegs R δ _ (pairLegs_pairLegs φ.1) _ (by
      rintro (l | m) <;> simp [pairLegs, JacobiDiagram.exchangeShared]),
    LMO.relabelLegs_relabelLegs, LMO.relabelLegs_relabelLegs]
  exact LinearMap.congr_fun (Space.relabelLegs_eq_of_isEmpty _ _) _

/-- Property. When all legs of a graph have different marks there is one way of gluing them to legs
with the same marks, and the pairing is the fusion. -/
theorem pairing_eq_fuse (δ : R) {c : L → X} (hc : Function.Injective c) (x y : Space R L) :
    pairing R δ (DiagramSpace.ofSpace R c x) (DiagramSpace.ofSpace R c y) =
      Space.relabelLegs R (Equiv.emptySum Empty Empty)
        (fuse R δ (Space.relabelLegs R (Equiv.sumEmpty L Empty).symm x)
          (Space.relabelLegs R (Equiv.sumEmpty L Empty).symm y)) := by
  let _ : Unique {φ : L ≃ L // ∀ l, c (φ l) = c l} :=
    ⟨⟨⟨Equiv.refl L, fun l => rfl⟩⟩, fun φ => Subtype.ext (Equiv.ext fun l => hc (φ.2 l))⟩
  rw [pairing_eq_sum_fuse, Fintype.sum_unique]
  rfl

/-- Property. The pairing commutes with a change of the coefficients. So the pairing over the ring
of polynomials in the variable `δ`, in which every circle is kept, determines all others. -/
theorem baseChange_pairing {S : Type*} [CommRing S] (f : R →+* S) (δ : R) (G : Diagram V L)
    (H : Diagram W M) (c : L → X) (d : M → X) :
    Space.baseChange f Empty (pairing R δ (DiagramSpace.of R G c) (DiagramSpace.of R H d)) =
      pairing S (f δ) (DiagramSpace.of S G c) (DiagramSpace.of S H d) := by
  classical
  rw [pairing_of_of, pairing_of_of, map_sum]
  exact Finset.sum_congr rfl fun φ _ => by rw [map_smulₛₗ, map_pow, Space.baseChange_cls]

/-- Value. The pairing of two graphs without trivalent vertices: every way of gluing gives a union
of circles, each of which counts as `δ`. -/
theorem pairing_of_isEmpty [IsEmpty V] [IsEmpty W] (δ : R) (G : Diagram V L) (H : Diagram W M)
    (c : L → X) (d : M → X) [Fintype {φ : L ≃ M // ∀ l, d (φ l) = c l}] :
    pairing R δ (DiagramSpace.of R G c) (DiagramSpace.of R H d) =
      (∑ φ : {φ : L ≃ M // ∀ l, d (φ l) = c l}, δ ^ (G.sum H).glueLoops (pairLegs φ.1)) • 1 := by
  rw [← DiagramSpace.ofSpace_cls, ← DiagramSpace.ofSpace_cls, pairing_ofSpace, glueMarked_apply,
    Finset.sum_smul]
  exact Finset.sum_congr rfl fun φ _ => by
    rw [Space.union_cls_cls, NegativeIntegral.contract_of_isEmpty]

/-- Value. Two struts can be glued in two ways, directly or crosswise, as far as the marks allow it,
and each way closes one circle. -/
theorem pairing_strut [DecidableEq X] (δ : R) (x y z w : X) :
    pairing R δ (DiagramSpace.strut R x y) (DiagramSpace.strut R z w) =
      ((if x = z ∧ y = w then δ else 0) + if x = w ∧ y = z then δ else 0) • 1 := by
  have h1 : ∀ φ : Fin 2 ≃ Fin 2, (NegativeIntegral.strutGraph.sum
      NegativeIntegral.strutGraph).glueLoops (pairLegs φ) = 1 := by decide
  have h2 : (Finset.univ : Finset (Fin 2 ≃ Fin 2)) = {1, Equiv.swap 0 1} := by decide
  refine (pairing_of_isEmpty R δ NegativeIntegral.strutGraph NegativeIntegral.strutGraph ![x, y]
    ![z, w]).trans ?_
  congr 1
  rw [← Finset.sum_subtype (Finset.univ.filter fun φ : Fin 2 ≃ Fin 2 =>
    ∀ l, ![z, w] (φ l) = ![x, y] l) (by simp) fun φ => δ ^ (NegativeIntegral.strutGraph.sum
      NegativeIntegral.strutGraph).glueLoops (pairLegs φ), Finset.sum_filter, h2,
    Finset.sum_pair (by decide)]
  simp only [h1, pow_one, Fin.forall_fin_two]
  simp [eq_comm]

/-- Value. A strut whose ends have the same mark is glued to itself in two ways: with several legs
of one mark the pairing is not a single gluing. -/
theorem pairing_strut_self (δ : R) (x : X) :
    pairing R δ (DiagramSpace.strut R x x) (DiagramSpace.strut R x x) = (2 * δ) • 1 := by
  classical
  rw [pairing_strut, if_pos ⟨rfl, rfl⟩, two_mul]

/-- Value. The pairing of two tripods whose legs have three different marks is minus the theta
graph, which has both vertices oriented counterclockwise. -/
theorem pairing_tripod (δ : R) {c : Fin 3 → X} (hc : Function.Injective c) :
    pairing R δ (DiagramSpace.of R Diagram.tripod c) (DiagramSpace.of R Diagram.tripod c) =
      - Diagram.theta.cls R := by
  let T := Diagram.tripod.relabelLegs (Equiv.sumEmpty (Fin 3) Empty).symm
  have h1 : (T.sum T).glueLoops (JacobiDiagram.exchangeShared (Fin 3) Empty Empty) = 0 := by decide
  have h2 : JacobiDiagram.glueLegs T T = ((Diagram.theta.conj (Equiv.swap (Sum.inl (1, 1))
      (Sum.inl (1, 2)))).relabel finSumFinEquiv.symm).relabelLegs
        (Equiv.emptySum Empty Empty).symm := by
    apply Diagram.ext
    decide
  rw [← DiagramSpace.ofSpace_cls, pairing_eq_fuse R δ hc, Space.relabelLegs_cls, fuse_cls, h1,
    pow_zero, one_smul, h2, ← Space.relabelLegs_cls, LMO.relabelLegs_relabelLegs,
    Equiv.symm_trans_self, LMO.relabelLegs_refl, Diagram.cls_relabel,
    Diagram.cls_swap_slots _ _ (by decide)]

/-- Twin. When circles count as zero, the pairing is that of Cheptea, Habiro and Massuyeau for
diagrams all of whose legs are glued. -/
theorem pairing_zero (x y : DiagramSpace R X) :
    DiagramSpace.pairing R Empty Empty X (DiagramSpace.recolour R Sum.inr x)
        (DiagramSpace.recolour R Sum.inr y) =
      DiagramSpace.ofSpace R (fun e : Empty => e.elim) (pairing R 0 x y) := by
  classical
  refine LinearMap.congr_fun₂ (f := (DiagramSpace.pairing R Empty Empty X).compl₁₂
    (DiagramSpace.recolour R Sum.inr).toLinearMap (DiagramSpace.recolour R Sum.inr).toLinearMap)
    (g := (pairing R 0).compr₂ (DiagramSpace.ofSpace R fun e : Empty => e.elim))
    (DiagramSpace.hom_ext fun n L _ _ G c => DiagramSpace.hom_ext fun m M _ _ H d => ?_) x y
  rw [LinearMap.compl₁₂_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
    DiagramSpace.recolour_of, DiagramSpace.recolour_of, DiagramSpace.pairing_of_of,
    LinearMap.compr₂_apply, pairing_of_of, map_sum]
  let e : {φ : L ≃ M // ∀ l, d (φ l) = c l} ≃
      DiagramSpace.ColourBijection (C := Empty) (C' := Empty) (Sum.inr ∘ c) (Sum.inr ∘ d) :=
    (Equiv.equivCongr (Equiv.subtypeUnivEquiv fun _ => rfl).symm
      (Equiv.subtypeUnivEquiv fun _ => rfl).symm).subtypeEquiv fun φ =>
        ⟨fun h a => congrArg some (h a.1), fun h l => Option.some_injective _ (h ⟨l, rfl⟩)⟩
  refine (Fintype.sum_equiv e _ _ fun φ => ?_).symm
  have h : (e φ).matching = pairLegs φ.1 := by
    funext z
    rcases z with l | m <;> rfl
  have key : ∀ (μ : L ⊕ M → L ⊕ M) (hμ : ∀ z, μ (μ z) = z) (col : {z // μ z = z} → Empty ⊕ Empty),
      μ = pairLegs φ.1 → DiagramSpace.ofSpace R (fun e : Empty => e.elim)
        ((0 : R) ^ (G.sum H).glueLoops (pairLegs φ.1) • (((G.sum H).glue (pairLegs φ.1)
          ((G.sum H).glueValid_of_involutive (pairLegs_pairLegs φ.1))).relabelLegs
            (Equiv.equivEmpty _)).cls R) =
        (0 : R) ^ (G.sum H).glueLoops μ • DiagramSpace.of R ((G.sum H).glue μ
          ((G.sum H).glueValid_of_involutive hμ)) col := by
    rintro _ hμ col rfl
    rw [map_smul, DiagramSpace.ofSpace_cls]
    refine congrArg _ ?_
    exact DiagramSpace.of_map _ (Equiv.refl _) (Equiv.equivEmpty _) _ _ fun z => isEmptyElim z
  exact key _ (e φ).matching_matching _ h

/-- Twin. When circles count as zero, the pairing of graphs with legs of one mark is the inner
product of open diagrams. -/
theorem pairing_unit {n n' m m' : ℕ} (G : Diagram (Fin n) (Fin m)) (H : Diagram (Fin n') (Fin m')) :
    pairing R 0 (DiagramSpace.of R G fun _ => ()) (DiagramSpace.of R H fun _ => ()) =
      FullOpenSpace.innerProduct R (FullOpenSpace.of R n m G) (FullOpenSpace.of R n' m' H) := by
  classical
  rw [FullOpenSpace.innerProduct, FullOpenSpace.lift_of, FullOpenSpace.lift_of,
    Space.legPairing_apply, ← DiagramSpace.ofSpace_of, ← DiagramSpace.ofSpace_of, pairing_ofSpace,
    glueMarked_apply]
  exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun _ _ => rfl) _ _ fun _ => rfl

end Pairing

/-! ### The pairing with struts -/

section Struts

variable {K M X : Type}

/-- Two graphs without trivalent vertices have the same class when a bijection of their legs
respects the edges and the marks. -/
theorem of_eq_of_isEmpty {V W L : Type} [Fintype V] [Fintype W] [IsEmpty V] [IsEmpty W]
    [Fintype L] [Fintype M] {G : Diagram V L} {H : Diagram W M} (e : L ≃ M) {c : L → X} {d : M → X}
    (h : ∀ l, d (e l) = c l)
    (h' : ∀ l, H.pair (Sum.inr (e l)) = Sum.map (fun v => isEmptyElim v.1) e (G.pair (Sum.inr l))) :
    DiagramSpace.of R G c = DiagramSpace.of R H d := by
  refine (DiagramSpace.of_map G (Equiv.equivOfIsEmpty V W) e c d h).symm.trans
    (congrArg (fun G => DiagramSpace.of R G d) (Diagram.ext ?_))
  rintro (⟨v, _⟩ | m)
  · exact isEmptyElim v
  · obtain ⟨l, rfl⟩ := e.surjective m
    refine (Diagram.map_pair_apply _ G (Sum.inr l)).trans (Eq.trans ?_ (h' l).symm)
    rcases G.pair (Sum.inr l) with ⟨v, _⟩ | l'
    · exact isEmptyElim v
    · rfl

/-- A product of struts is the class of the graph that consists of these struts. -/
theorem prod_strut [Fintype K] (a b : K → X) :
    ∏ i, DiagramSpace.strut R (a i) (b i) =
      DiagramSpace.of R (strutsGraph K) (Sum.elim a b) := by
  refine Fintype.induction_empty_option (P := fun K _ => ∀ a b : K → X,
    ∏ i, DiagramSpace.strut R (a i) (b i) = DiagramSpace.of R (strutsGraph K) (Sum.elim a b))
    (fun K K' _ e ih a b => ?_) (fun a b => ?_) (fun K _ ih a b => ?_) K a b
  · let _ := Fintype.ofEquiv K' e.symm
    rw [← Fintype.prod_equiv e _ _ fun _ => rfl]
    refine (ih _ _).trans (of_eq_of_isEmpty R (Equiv.sumCongr e e) ?_ ?_) <;> rintro (k | k) <;> rfl
  · rw [Finset.univ_eq_empty, Finset.prod_empty, DiagramSpace.one_def]
    exact of_eq_of_isEmpty R (Equiv.equivOfIsEmpty _ _) (fun l => isEmptyElim l)
      fun l => isEmptyElim l
  · rw [Fintype.prod_option, ih, DiagramSpace.strut_eq, DiagramSpace.of_mul_of]
    let f : Unit ⊕ K ≃ Option K := (Equiv.sumComm _ _).trans (Equiv.optionEquivSumPUnit K).symm
    refine of_eq_of_isEmpty R ((Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr f f)) ?_ ?_ <;>
      rintro ((k | k) | (k | k)) <;> rfl

/-- Struts whose ends are all glued to legs join these legs in pairs. -/
theorem contract_struts [Fintype K] [DecidableEq K] [Fintype M] [DecidableEq M] (δ : R)
    (φ : M ≃ K ⊕ K) {σ : M → M} (hσ : ∀ m, φ (σ m) = (φ m).swap) (h : ∀ m, σ (σ m) = m)
    (e : {m // σ m = m} ≃ Empty) (y : Space R M) :
    Space.relabelLegs R (Equiv.equivEmpty _) (Space.contract R δ (pairLegs φ) (pairLegs_pairLegs φ)
      (Space.union R y ((strutsGraph K).cls R))) =
        Space.relabelLegs R e (Space.contract R δ σ h y) := by
  let i : K ↪ M := ⟨fun k => φ.symm (Sum.inl k), fun a b hab => by simpa using hab⟩
  let f := Equiv.ofBijective _ (strutLeg_bijective i)
  let τ : {z // strutMatching i z = z} → {z // strutMatching i z = z} := fun z => f (σ (f.symm z))
  have hτ : ∀ z, τ (τ z) = z := fun z => by simp [τ, h]
  have h1 := contract_contract δ (strutMatching_strutMatching i) hτ
    (Space.union R y ((strutsGraph K).cls R))
  rw [contract_union_struts, Space.contract_relabelLegs R δ f h hτ fun m => by simp [τ]] at h1
  have h2 : ∀ k, joinInv (strutMatching i) τ (Sum.inr k) = Sum.inl (φ.symm k) := by
    rintro (k | k)
    · exact joinInv_of_ne _ _ Sum.inl_ne_inr
    · have h3 : (⟨Sum.inr (Sum.inr k), rfl⟩ : {z // strutMatching i z = z}) = f (i k) :=
        Subtype.ext (strutLeg_apply i k).symm
      have h4 : σ (i k) = φ.symm (Sum.inr k) := by
        rw [Equiv.eq_symm_apply, hσ]
        exact congrArg Sum.swap (φ.apply_symm_apply _)
      refine (joinInv_of_fixed _ τ ⟨Sum.inr (Sum.inr k), rfl⟩).trans ?_
      rw [h3]
      simp only [τ, Equiv.symm_apply_apply, h4]
      exact strutLeg_of_not_exists i fun ⟨j, hj⟩ => Sum.inl_ne_inr (φ.symm.injective hj)
  have h3 : ∀ z, joinInv (strutMatching i) τ z = pairLegs φ z := by
    rintro (m | k)
    · have := joinInv_joinInv (strutMatching_strutMatching i) hτ (Sum.inr (φ m))
      rw [h2, φ.symm_apply_apply] at this
      exact this
    · exact h2 k
  have h4 := Space.contract_relabelLegs R δ (Equiv.refl _) (pairLegs_pairLegs φ)
    (joinInv_joinInv (strutMatching_strutMatching i) hτ) h3
    (Space.union R y ((strutsGraph K).cls R))
  rw [LMO.relabelLegs_refl] at h4
  rw [h4, Space.relabelLegs_relabelLegs] at h1
  generalize f.subtypeEquiv _ = g at h1
  have h5 := congrArg (Space.relabelLegs R (g.symm.trans e)) h1
  rw [Space.relabelLegs_relabelLegs, Space.relabelLegs_relabelLegs] at h5
  rw [Subsingleton.elim e (g.trans (g.symm.trans e)), h5]
  exact congrArg (fun f => Space.relabelLegs R f _) (Subsingleton.elim _ _)

/-- A bijection of two sets of marked legs that respects the marks is a family of bijections, one
for each mark. -/
def markedEquiv {L : Type} (c : L → X) (d : M → X) :
    {φ : L ≃ M // ∀ l, d (φ l) = c l} ≃ ∀ x, {l // c l = x} ≃ {m // d m = x} where
  toFun φ x := φ.1.subtypeEquiv fun l => by rw [φ.2]
  invFun ψ := ⟨(Equiv.sigmaFiberEquiv c).symm.trans
    ((Equiv.sigmaCongrRight ψ).trans (Equiv.sigmaFiberEquiv d)), fun l => (ψ (c l) ⟨l, rfl⟩).2⟩
  left_inv φ := Subtype.ext (Equiv.ext fun l => rfl)
  right_inv ψ := by
    funext x
    ext ⟨l, rfl⟩
    rfl

variable {m : ℕ}

/-- The marks of the ends of `m` struts `x — x` for every mark `x`. -/
def strutMarks (X : Type) (m : ℕ) : (X × Fin m) ⊕ (X × Fin m) → X := Sum.elim Prod.fst Prod.fst

theorem card_strutMarks (x : X) : Nat.card {z // strutMarks X m z = x} = 2 * m := by
  have e : {z : X × Fin m // z.1 = x} ≃ Fin m :=
    ⟨fun z => z.1.2, fun i => ⟨(x, i), rfl⟩, by rintro ⟨⟨_, i⟩, rfl⟩; rfl, fun i => rfl⟩
  rw [Nat.card_congr (Equiv.subtypeSum.trans (Equiv.sumCongr e e)), Nat.card_sum, Nat.card_fin,
    two_mul]

theorem isBalanced_iff_card [Finite M] {c : M → X} :
    NegativeIntegral.IsBalanced m c ↔ ∀ x, Nat.card {l // c l = x} = 2 * m := by
  refine forall_congr' fun x => ?_
  rw [← (Set.toFinite _).cast_ncard_eq, ← Nat.cast_inj (R := ℕ∞)]
  rfl

/-- The ways of gluing legs marked by `c` to the ends of `m` struts `x — x` for every mark `x`. -/
abbrev StrutGluing (m : ℕ) (c : M → X) : Type :=
  {φ : M ≃ (X × Fin m) ⊕ (X × Fin m) // ∀ l, strutMarks X m (φ l) = c l}

/-- The legs that are glued to the two ends of one strut form a pair. -/
def StrutGluing.pairs {c : M → X} (φ : StrutGluing m c) : NegativeIntegral.LegPairing c :=
  ⟨(φ.1.trans (Equiv.sumComm _ _)).trans φ.1.symm, fun l => by
    have h : φ.1 (((φ.1.trans (Equiv.sumComm _ _)).trans φ.1.symm) l) = (φ.1 l).swap := by simp
    refine ⟨by simp, fun h' => ?_, ?_⟩
    · rw [h'] at h
      rcases h'' : φ.1 l with z | z <;> simp [h''] at h
    · rw [← φ.2, ← φ.2, h]
      rcases φ.1 l with z | z <;> rfl⟩

theorem StrutGluing.apply_pairs {c : M → X} (φ : StrutGluing m c) (l : M) :
    φ.1 (φ.pairs.1 l) = (φ.1 l).swap := φ.1.apply_symm_apply _

/-- There are `(2 ^ m m!) ^ |X|` ways of gluing the ends of the struts to the legs that give the
same pairs of legs. -/
theorem card_strutGluing [Finite M] [Fintype X] {c : M → X} (hc : NegativeIntegral.IsBalanced m c)
    (π : NegativeIntegral.LegPairing c) :
    Nat.card {φ : StrutGluing m c // φ.pairs = π} = (2 ^ m * m.factorial) ^ Fintype.card X := by
  refine (Nat.card_congr ((markedEquiv c (strutMarks X m)).subtypeEquiv (q := fun ψ => ∀ x, ∀ l,
    (ψ x l).1.swap = (ψ x ⟨π.1 l.1, (π.2 l.1).2.2.trans l.2⟩).1) fun φ => ?_)).trans ?_
  · refine Iff.trans (b := ∀ l, (φ.1 l).swap = φ.1 (π.1 l)) ?_
      ⟨fun h x l => h l.1, fun h l => h (c l) ⟨l, rfl⟩⟩
    rw [Subtype.ext_iff, Equiv.ext_iff]
    exact forall_congr' fun l => by rw [← StrutGluing.apply_pairs, φ.1.injective.eq_iff]
  refine (Nat.card_congr (Equiv.subtypePiEquivPi (p := fun x
    (β : {l // c l = x} ≃ {z // strutMarks X m z = x}) => ∀ l,
      (β l).1.swap = (β ⟨π.1 l.1, (π.2 l.1).2.2.trans l.2⟩).1))).trans ?_
  rw [Nat.card_pi, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun x _ => ?_
  let s : Equiv.Perm {l // c l = x} := π.1.subtypeEquiv fun l => by rw [(π.2 l).2.2]
  let f : Equiv.Perm {z // strutMarks X m z = x} :=
    (Equiv.sumComm _ _).subtypeEquiv (by rintro (z | z) <;> rfl)
  rw [← StatementNotions.AxelrodSinger.card_equiv_pairing (s := s) (f := f)
    (fun l => ⟨Subtype.ext (π.2 l.1).1, fun h => (π.2 l.1).2.1 (congrArg Subtype.val h)⟩)
    (fun z => ⟨Subtype.ext (Sum.swap_swap _), fun h => ?_⟩) (isBalanced_iff_card.1 hc x)
    (card_strutMarks x)]
  · exact Nat.card_congr (Equiv.subtypeEquivRight fun β => forall_congr' fun l =>
      ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩)
  · obtain ⟨z | z, hz⟩ := z
    exacts [Sum.inr_ne_inl (congrArg Subtype.val h), Sum.inl_ne_inr (congrArg Subtype.val h)]

/-- **The source's use of the pairing.** The formal integral in dimension `-2 m` is the pairing with
the product, over the marks `x`, of `(1 / m!) (½ ∂ₓ — ∂ₓ) ^ m`, where a circle counts as `-2 m`. -/
theorem pairing_struts {k : Type*} [Field k] [CharZero k] [Fintype X] (m : ℕ)
    (G : DiagramSpace k X) :
    pairing k (-2 * m) (∏ x, (m.factorial : k)⁻¹ • ((2 : k)⁻¹ • DiagramSpace.strut k x x) ^ m) G =
      NegativeIntegral.value k X m G := by
  classical
  have h : ∏ x : X, (m.factorial : k)⁻¹ • ((2 : k)⁻¹ • DiagramSpace.strut k x x) ^ m =
      (((2 ^ m * m.factorial) ^ Fintype.card X : ℕ) : k)⁻¹ •
        DiagramSpace.of k (strutsGraph (X × Fin m)) (strutMarks X m) := by
    rw [strutMarks, ← prod_strut, Fintype.prod_prod_type]
    simp only [smul_pow, smul_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.smul_prod]
    congr 1
    push_cast
    rw [← inv_pow, mul_inv_rev, inv_pow]
  rw [h, map_smul, LinearMap.smul_apply, pairing_comm]
  refine LinearMap.congr_fun (f := (((2 ^ m * m.factorial) ^ Fintype.card X : ℕ) : k)⁻¹ •
    (pairing k (-2 * m : k)).flip _) (DiagramSpace.hom_ext fun n L _ _ H c => ?_) G
  rw [LinearMap.smul_apply, LinearMap.flip_apply, NegativeIntegral.value, DiagramSpace.lift_of,
    ← DiagramSpace.ofSpace_cls, ← DiagramSpace.ofSpace_cls, pairing_ofSpace, glueMarked_apply]
  generalize H.cls k = x
  split_ifs with hb
  · let _ := Fintype.ofFinite (NegativeIntegral.LegPairing c)
    rw [NegativeIntegral.gluePairs, LinearMap.sum_apply,
      ← Fintype.sum_fiberwise (StrutGluing.pairs (m := m) (c := c)), Finset.smul_sum]
    refine Finset.sum_congr (by congr!) fun π _ => ?_
    rw [Finset.sum_congr rfl fun φ _ => contract_struts k _ φ.1.1 (σ := π.1)
      (fun l => by have h := φ.1.apply_pairs l; rwa [φ.2] at h) (fun l => (π.2 l).1)
      (Equiv.equivOfIsEmpty _ _) x, Finset.sum_const, Finset.card_univ,
      Nat.card_eq_fintype_card.symm.trans (card_strutGluing hb π), ← Nat.cast_smul_eq_nsmul k,
      smul_smul, inv_mul_cancel₀, one_smul]
    · rfl
    · exact_mod_cast (by positivity : 0 < (2 ^ m * m.factorial) ^ Fintype.card X).ne'
  · have : IsEmpty (StrutGluing m c) := ⟨fun φ => hb (isBalanced_iff_card.2 fun x =>
      (Nat.card_congr (φ.1.subtypeEquiv fun l => by rw [φ.2 l])).trans (card_strutMarks x))⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty, smul_zero, LinearMap.zero_apply]

end Struts

/-! ### The internal degree -/

section InternalPart

variable (L : Type*) [DecidableEq L]

/-- Property. The class of a graph has the number of its trivalent vertices as internal degree. -/
theorem cls_mem_internalPart {V : Type*} [Fintype V] (D : Diagram V L) :
    D.cls R ∈ internalPart R L (Fintype.card V) :=
  Space.cls_mem_trivalentPart R D

/-- Property. The space of graphs is the direct sum of its parts of internal degree `0, 1, …`. -/
theorem isInternal_internalPart : DirectSum.IsInternal (internalPart R L) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun d => ?_) ?_
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    have h : ⨆ j, ⨆ _ : j ≠ d, internalPart R L j ≤ LinearMap.ker (Space.vertexProj R L d) :=
      iSup₂_le fun j hj y hy => by
        rw [LinearMap.mem_ker, Space.vertexProj_of_mem_trivalentPart hy, if_neg hj]
    have h' := Space.vertexProj_of_mem_trivalentPart (d := d) hx
    rw [if_pos rfl] at h'
    rw [← h']
    exact h hx'
  · rw [eq_top_iff]
    rintro x -
    induction x using Space.induction_on with
    | h0 => exact zero_mem _
    | hof n D =>
      exact Submodule.mem_iSup_of_mem n (Space.of_mem_trivalentPart R n D)
    | hadd x y hx hy => exact add_mem hx hy
    | hsmul r x hx => exact Submodule.smul_mem _ r hx

end InternalPart

/-- Example. A strut has internal degree zero and, over a nontrivial ring, no other. -/
theorem strut_mem_internalPart_iff [Nontrivial R] (d : ℕ) :
    (struts (L := Fin 2) ![1, 0] (by decide) (by decide)).cls R ∈ internalPart R (Fin 2) d ↔
      d = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hd
    have h0 := Space.vertexProj_of_mem_trivalentPart (d := 0) h
    rw [if_neg hd, Diagram.cls_fin, Space.vertexProj_of, if_pos rfl] at h0
    let f : Space R (Fin 2) →ₗ[R] R := Space.lift (fun n _ => if n = 0 then 1 else 0)
      (fun _ _ _ => rfl)
      (fun n D v i j _ => by rw [if_neg (by rintro rfl; exact v.elim0), neg_zero])
      (fun n D v w _ _ => by rw [if_neg (by rintro rfl; exact v.elim0), add_zero])
    have h1 := congrArg f h0
    rw [map_zero, Space.lift_of, if_pos rfl] at h1
    exact one_ne_zero h1
  · rintro rfl
    exact cls_mem_internalPart R (Fin 2) (V := Fin 0) _

end Published2.LegPairing.Sanity

end
