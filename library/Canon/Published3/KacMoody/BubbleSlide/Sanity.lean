/-
Tests for the bubble slides.
-/
import Canon.Lemmas.Bicategory.PresentedCell
import Canon.Lemmas.Bicategory.PresentedCharacter
import Canon.Lemmas.FurtherTheory.KacMoody.BubbleSlides
import Canon.Published3.KacMoody.BubbleSlide

namespace Published3

open CategoryTheory Bicategory KacMoody PresentedBicategory

universe u v w

section Free

variable {k : Type w} [CommRing k]

/-- Scalars for the generators of `sl₂`: the cup of the clockwise bubbles in the region `2` has the
scalar `ξ`, and every other generator has the scalar `1`. -/
noncomputable def cupValue (ξ : k) : Gen Unit ℤ (LeftGen Unit ℤ) → k :=
  open Classical in fun g => if g = Gen.lunit () 2 then ξ else 1

/-- The free 2-category on the generators of the 2-category of `sl₂`. -/
abbrev FreeU (k : Type w) [CommRing k] : Type :=
  PresentedBicategory k (act fun _ : Unit => (2 : ℤ)) (Gen.reg leftReg) (Gen.dom leftDom)
    (Gen.cod leftCod) fun _ _ _ => ∅

/-- The linear forms on the 2-morphisms of the free 2-category given by the scalars `cupValue`. -/
noncomputable def cupForm (ξ : k) {a b : FreeU k} (f g : a ⟶ b) : (f ⟶ g) →ₗ[k] k :=
  character (S := Set.univ) (val := cupValue ξ) (fun _ _ _ _ h => absurd h (Set.notMem_empty _)) f g

/-- The value of `cupForm` on a product of dots, cups and caps. -/
theorem cupForm_cell (ξ : k) {a b : FreeU k} {f g : a ⟶ b}
    {m : PreCell k (Letter Unit) (Gen Unit ℤ (LeftGen Unit ℤ))}
    (hm : m ∈ cells k (act fun _ : Unit => (2 : ℤ)) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) a.as f.1 g.1) :
    cupForm ξ f g (cell f g m hm) = FreeAlgebra.lift k (fun l => cupValue ξ l.2.1) m := by
  refine (character_cell _ (supported_univ _ _) (supported_univ _ _) hm).trans ?_
  congr 1
  refine FreeAlgebra.hom_ext (funext fun l => ?_)
  simp [charHom, layerVal, supported_univ]

/-- The form `cupForm` is multiplicative. -/
theorem cupForm_comp (ξ : k) {a b : FreeU k} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    cupForm ξ f h (η ≫ θ) = cupForm ξ f g η * cupForm ξ g h θ :=
  character_comp _ η θ

/-- Words beside a diagram do not change its value. -/
theorem lift_whisk (ξ : k) (u v : List (Letter Unit))
    (m : PreCell k (Letter Unit) (Gen Unit ℤ (LeftGen Unit ℤ))) :
    FreeAlgebra.lift k (fun l => cupValue ξ l.2.1) (whisk k u v m) =
      FreeAlgebra.lift k (fun l => cupValue ξ l.2.1) m := by
  suffices h : (FreeAlgebra.lift k fun l => cupValue ξ l.2.1).comp (whisk k u v) =
      FreeAlgebra.lift k fun l => cupValue ξ l.2.1 from AlgHom.congr_fun h m
  exact FreeAlgebra.hom_ext (funext fun l => by simp [whisk])

/-- A strand on the left of a closed diagram does not change its value. -/
theorem cupForm_drawRight (ξ : k) {a b : FreeU k} (f : a ⟶ b) (s : End (𝟙 a)) :
    cupForm ξ _ _ (drawRight f s) = cupForm ξ _ _ s := by
  obtain ⟨m, hm, rfl⟩ := exists_cell s
  rw [drawRight, Iso.conj_apply, cupForm_comp, cupForm_comp, cell_whiskerRight,
    leftUnitor_hom_eq_cell, leftUnitor_inv_eq_cell, cupForm_cell, cupForm_cell, cupForm_cell,
    cupForm_cell, map_one, one_mul, mul_one, lift_whisk]

/-- A strand on the right of a closed diagram does not change its value. -/
theorem cupForm_drawLeft (ξ : k) {a b : FreeU k} (f : a ⟶ b) (s : End (𝟙 b)) :
    cupForm ξ _ _ (drawLeft f s) = cupForm ξ _ _ s := by
  obtain ⟨m, hm, rfl⟩ := exists_cell s
  rw [drawLeft, Iso.conj_apply, cupForm_comp, cupForm_comp, whiskerLeft_cell,
    rightUnitor_hom_eq_cell, rightUnitor_inv_eq_cell, cupForm_cell, cupForm_cell, cupForm_cell,
    cupForm_cell, map_one, one_mul, mul_one, lift_whisk]

/-- The values of the bubbles in the region `0`. -/
theorem cupForm_eq_one (ξ : k) {b : End (𝟙 (PresentedBicategory.mk 0 : FreeU k))}
    (hb : b ∈ bubbles _ _ () 0) : cupForm ξ _ _ b = 1 := by
  obtain ⟨m, rfl | rfl⟩ := hb
  · refine (cupForm_cell ξ _).trans ?_
    simp [gen, cupValue, Gen.lunit, Gen.dot, Gen.counit, Gen.extra]
  · refine (cupForm_cell ξ _).trans ?_
    simp [gen, cupValue, Gen.lunit, Gen.dot, Gen.unit, Gen.lcounit, Gen.extra]

/-- The value of the clockwise bubble without dots in the region `2`. -/
theorem cupForm_bubblePair (ξ : k) :
    cupForm ξ _ _ ((bubblePair () 2 0).1 : End (𝟙 (PresentedBicategory.mk 2 : FreeU k))) = ξ := by
  refine (cupForm_cell ξ _).trans ?_
  simp [gen, cupValue, Gen.lunit, Gen.dot, Gen.counit, Gen.extra]

/-- Bubbles do not slide through strands in the free 2-category on the generators. -/
theorem not_bubbleSlide [Nontrivial k] :
    ¬ BubbleSlide (k := k) (fun _ : Unit => (2 : ℤ)) (fun _ _ _ => ∅) () () 0 := by
  intro h
  have h1 (ξ : k) : ∀ x ∈ Algebra.adjoin k (insert (Presented.dot () 0)
      (drawRight (Presented.E () 0 : (PresentedBicategory.mk 0 : FreeU k) ⟶ _) ''
        bubbles _ _ () 0)),
      cupForm ξ _ _ x = cupForm 1 _ _ x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨b, hb, rfl⟩
      · rw [Presented.dot_eq_cell, cupForm_cell, cupForm_cell]
        simp [gen, cupValue, Gen.lunit, Gen.dot, Gen.extra]
      · rw [cupForm_drawRight, cupForm_drawRight, cupForm_eq_one ξ hb, cupForm_eq_one 1 hb]
    | algebraMap r =>
      have h2 (ζ : k) : cupForm ζ _ _ (1 : End (Presented.E () 0 :
          (PresentedBicategory.mk 0 : FreeU k) ⟶ _)) = 1 :=
        (cupForm_cell ζ (one_mem_cells _ _)).trans (map_one _)
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h2, h2]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | mul x y _ _ hx hy => rw [End.mul_def, cupForm_comp, cupForm_comp, hx, hy]
  have h2 := h1 0 _ (h.1 (bubblePair () 2 0).1 ⟨0, Or.inl rfl⟩)
  rw [cupForm_drawLeft, cupForm_drawLeft] at h2
  exact zero_ne_one ((cupForm_bubblePair 0).symm.trans (h2.trans (cupForm_bubblePair 1)))

end Free

section Slide

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}

/-- The operator `T` on the families of 2-morphisms acts on the endomorphisms of `E_j 1_λ` by the
composition with the endomorphism `y`. -/
def ActsBy (j : I) (lam : X) (T : Module.End k (UFam k α R lam))
    (y : End (Presented.E j lam : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
      (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ _)) : Prop :=
  ∀ f : UFam k α R lam, T f [(1, j)] [(1, j)] = Hom₂.comp y (f [(1, j)] [(1, j)])

/-- A polynomial in operators that act by endomorphisms of `E_j 1_λ` acts by a polynomial in these
endomorphisms. -/
theorem exists_actsBy {j : I} {lam : X} {O : Set (Module.End k (UFam k α R lam))}
    {S : Set (End (Presented.E j lam : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
      (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ _))}
    (hO : ∀ T ∈ O, ∃ y ∈ S, ActsBy j lam T y) {T : Module.End k (UFam k α R lam)}
    (hT : T ∈ Algebra.adjoin k O) : ∃ y ∈ Algebra.adjoin k S, ActsBy j lam T y := by
  induction hT using Algebra.adjoin_induction with
  | mem T hT =>
    obtain ⟨y, hy, h⟩ := hO T hT
    exact ⟨y, Algebra.subset_adjoin hy, h⟩
  | algebraMap r =>
    refine ⟨algebraMap k _ r, Subalgebra.algebraMap_mem _ r, fun f => ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    exact ((Hom₂.smul_comp r _ _).trans (congrArg (r • ·) (Hom₂.one_comp _))).symm
  | add T T' _ _ hT hT' =>
    obtain ⟨y, hy, h⟩ := hT
    obtain ⟨y', hy', h'⟩ := hT'
    exact ⟨y + y', add_mem hy hy', fun f =>
      (congrArg₂ (· + ·) (h f) (h' f)).trans (Hom₂.add_comp _ _ _).symm⟩
  | mul T T' _ _ hT hT' =>
    obtain ⟨y, hy, h⟩ := hT
    obtain ⟨y', hy', h'⟩ := hT'
    exact ⟨y' * y, mul_mem hy' hy, fun f =>
      ((h (T' f)).trans (congrArg (Hom₂.comp y) (h' f))).trans (Hom₂.comp_assoc _ _ _).symm⟩

/-- A closed diagram on the right of a strand, with the letters of the strand written before it. -/
theorem drawRight_cell {a b : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) R} (f : a ⟶ b) {m : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a.as [] [])
    (hm' : whisk k f.1 [] m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) a.as f.1 f.1) :
    drawRight f (cell (𝟙 a) (𝟙 a) m hm) = cell f f (whisk k f.1 [] m) hm' := by
  rw [drawRight, Iso.conj_apply, cell_whiskerRight, leftUnitor_hom_eq_cell,
    leftUnitor_inv_eq_cell, cell_comp_cell, cell_comp_cell]
  exact cell_congr (by simp)

/-- A closed diagram on the left of a strand, with the letters of the strand written after it. -/
theorem drawLeft_cell {a b : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) R} (f : a ⟶ b) {m : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) b.as [] [])
    (hm' : whisk k [] f.1 m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) a.as f.1 f.1) :
    drawLeft f (cell (𝟙 b) (𝟙 b) m hm) = cell f f (whisk k [] f.1 m) hm' := by
  rw [drawLeft, Iso.conj_apply, whiskerLeft_cell, rightUnitor_hom_eq_cell,
    rightUnitor_inv_eq_cell, cell_comp_cell, cell_comp_cell]
  exact cell_congr (by simp)

/-- The operator of a diagram on the strand `E_j 1_λ`. -/
theorem actsBy_cell (j : I) (lam : X) {γ : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hγ : γ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
      [(1, j)] [(1, j)]) {T : Module.End k (UFam k α R lam)}
    (hT : rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam γ = T) :
    ActsBy j lam T (cell _ _ γ hγ) := fun f =>
  hT ▸ rep_apply_of_mem_cells hγ f _

open FurtherTheory.BubbleSlides in
/-- The operators of the bubbles on the right of `E_j 1_λ`. -/
theorem actsBy_drawRight (i j : I) (lam : X) (m : ℕ) :
    ActsBy (α := α) (R := R) j lam (ZbubCW lam [(1, j)] i m [])
        (drawRight (Presented.E j lam) (bubblePair i lam m).1) ∧
      ActsBy (α := α) (R := R) j lam (ZbubCCW lam [(1, j)] i m [])
        (drawRight (Presented.E j lam) (bubblePair i lam m).2) := by
  constructor
  · have h1 := drawRight_cell (α := α) (R := R) (Presented.E j lam) (bubbleCW_mem_cells lam i m)
      (whisk_right_mem_cells (bubbleCW_mem_cells lam i m))
    exact h1 ▸ actsBy_cell j lam _ (rep_cwRight lam i j m)
  · have h1 := drawRight_cell (α := α) (R := R) (Presented.E j lam) (bubbleCCW_mem_cells lam i m)
      (whisk_right_mem_cells (bubbleCCW_mem_cells lam i m))
    exact h1 ▸ actsBy_cell j lam _ (rep_ccwRight lam i j m)

open FurtherTheory.BubbleSlides in
/-- The operators of the bubbles on the left of `E_j 1_λ`. -/
theorem actsBy_drawLeft (i j : I) (lam : X) (m : ℕ) :
    ActsBy (α := α) (R := R) j lam (ZbubCW lam [] i m [(1, j)])
        (drawLeft (Presented.E j lam) (bubblePair i (lam + α j) m).1) ∧
      ActsBy (α := α) (R := R) j lam (ZbubCCW lam [] i m [(1, j)])
        (drawLeft (Presented.E j lam) (bubblePair i (lam + α j) m).2) := by
  constructor
  · have h1 := drawLeft_cell (α := α) (R := R) (Presented.E j lam)
      (bubbleCW_mem_cells (lam + α j) i m) (whisk_left_mem_cells (bubbleCW_mem_cells _ i m))
    exact h1 ▸ actsBy_cell j lam _ (rep_cwLeft lam i j m)
  · have h1 := drawLeft_cell (α := α) (R := R) (Presented.E j lam)
      (bubbleCCW_mem_cells (lam + α j) i m) (whisk_left_mem_cells (bubbleCCW_mem_cells _ i m))
    exact h1 ▸ actsBy_cell j lam _ (rep_ccwLeft lam i j m)

/-- If an operator is a polynomial in other operators on the entries at `E_j`, then its endomorphism
is a polynomial in the endomorphisms of the others. -/
theorem mem_adjoin_of_actsBy {j : I} {lam : X} {O : Set (Module.End k (UFam k α R lam))}
    {S : Set (End (Presented.E j lam : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
      (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ _))}
    (hO : ∀ T ∈ O, ∃ y ∈ S, ActsBy j lam T y) {T : Module.End k (UFam k α R lam)}
    {b : End (Presented.E j lam : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
      (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ _)} (hb : ActsBy j lam T b)
    (hT : ∃ D ∈ Algebra.adjoin k O, ∀ f, T f = D (P lam [] [(1, j)] f)) :
    b ∈ Algebra.adjoin k S := by
  obtain ⟨D, hD, h1⟩ := hT
  obtain ⟨y, hy, h2⟩ := exists_actsBy hO hD
  suffices b = y from this ▸ hy
  have h3 := congrFun (congrFun (h1 (idFam k _ _ _ _ _ lam)) [(1, j)]) [(1, j)]
  rw [hb, h2] at h3
  have h4 : P lam [] [(1, j)] (idFam k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      R lam) [(1, j)] [(1, j)] = Hom₂.one R lam [(1, j)] :=
    (wordProj_apply_self _ _ _ _).trans (idFam_self _ _)
  rw [idFam_self, h4] at h3
  exact (Hom₂.comp_one b).symm.trans (h3.trans (Hom₂.comp_one y))

/-- The operators of the dot on `E_j 1_λ` and of further endomorphisms. -/
theorem exists_actsBy_insert {j : I} {lam : X} {O : Set (Module.End k (UFam k α R lam))}
    {S : Set (End (Presented.E j lam : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
      (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ _))}
    (hO : ∀ T ∈ O, ∃ y ∈ S, ActsBy j lam T y) :
    ∀ T ∈ insert (Zdot lam [] j []) O, ∃ y ∈ insert (Presented.dot j lam) S, ActsBy j lam T y := by
  rintro T (rfl | hT)
  · refine ⟨_, Set.mem_insert _ _, ?_⟩
    rw [Presented.dot_eq_cell]
    exact actsBy_cell j lam _ (FurtherTheory.BubbleSlides.rep_dotOn lam j)
  · obtain ⟨y, hy, h⟩ := hO T hT
    exact ⟨y, Set.mem_insert_of_mem _ hy, h⟩

variable {Q : I → I → MvPolynomial (Fin 2) k} {h : I → X →+ ℤ} {c : X → I → kˣ}

/-- Bubbles slide through a strand when their operators do. -/
theorem bubbleSlide_of_operators {i j : I} {lam : X}
    (hL : ∀ B ∈ Spanning.bubAt k α R lam [] i [(1, j)],
      ∃ D ∈ Algebra.adjoin k (insert (Zdot lam [] j []) (Spanning.bubAt k α R lam [(1, j)] i [])),
        ∀ f : UFam k α R lam, B f = D (P lam [] [(1, j)] f))
    (hR : ∀ B ∈ Spanning.bubAt k α R lam [(1, j)] i [],
      ∃ D ∈ Algebra.adjoin k (insert (Zdot lam [] j []) (Spanning.bubAt k α R lam [] i [(1, j)])),
        ∀ f : UFam k α R lam, B f = D (P lam [] [(1, j)] f)) :
    BubbleSlide α R i j lam := by
  have h1 : ∀ T ∈ Spanning.bubAt k α R lam [(1, j)] i [],
      ∃ y ∈ drawRight (Presented.E j lam) '' bubbles α R i lam, ActsBy j lam T y := by
    rintro _ ⟨m, rfl | rfl⟩
    · exact ⟨_, ⟨_, ⟨m, Or.inl rfl⟩, rfl⟩, (actsBy_drawRight i j lam m).1⟩
    · exact ⟨_, ⟨_, ⟨m, Or.inr rfl⟩, rfl⟩, (actsBy_drawRight i j lam m).2⟩
  have h2 : ∀ T ∈ Spanning.bubAt k α R lam [] i [(1, j)],
      ∃ y ∈ drawLeft (Presented.E j lam) '' bubbles α R i (lam + α j), ActsBy j lam T y := by
    rintro _ ⟨m, rfl | rfl⟩
    · exact ⟨_, ⟨_, ⟨m, Or.inl rfl⟩, rfl⟩, (actsBy_drawLeft i j lam m).1⟩
    · exact ⟨_, ⟨_, ⟨m, Or.inr rfl⟩, rfl⟩, (actsBy_drawLeft i j lam m).2⟩
  constructor
  · rintro _ ⟨m, rfl | rfl⟩
    · exact mem_adjoin_of_actsBy (exists_actsBy_insert h1) (actsBy_drawLeft i j lam m).1
        (hL _ ⟨m, Or.inl rfl⟩)
    · exact mem_adjoin_of_actsBy (exists_actsBy_insert h1) (actsBy_drawLeft i j lam m).2
        (hL _ ⟨m, Or.inr rfl⟩)
  · rintro _ ⟨m, rfl | rfl⟩
    · exact mem_adjoin_of_actsBy (exists_actsBy_insert h2) (actsBy_drawRight i j lam m).1
        (hR _ ⟨m, Or.inl rfl⟩)
    · exact mem_adjoin_of_actsBy (exists_actsBy_insert h2) (actsBy_drawRight i j lam m).2
        (hR _ ⟨m, Or.inr rfl⟩)

variable (h Q c) in
/-- The relations of the 2-category `U` of Khovanov and Lauda. -/
abbrev uRel (α : I → X) (lam : X) (x y : List (Letter I)) :
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X))) :=
  coreRel k α Q lam x y ∪ extendedRel k α h c lam x y

instance : HasCoreRel α Q (uRel Q h c α) :=
  ⟨fun _ _ _ => Set.subset_union_left⟩

instance : HasLeftRel α h Q c (uRel Q h c α) :=
  ⟨fun _ _ _ => Set.subset_union_right⟩

/-- In `U` the bubbles of a colour slide through the strands of the same colour. -/
theorem bubbleSlide_self {i : I} (hQ : Q i i = 0) (lam : X) :
    BubbleSlide α (uRel Q h c α) i i lam := by
  refine bubbleSlide_of_operators (fun B hB => ?_) fun B hB =>
    Spanning.bubbleSlide_E_same_right (h := h) (c := c) hQ lam [] [] B hB
  have h1 := Spanning.bubbleSlide_E_same (h := h) (c := c) hQ lam [] [] B hB
  rwa [Spanning.ZdotL_E] at h1

/-- **Bubble slides** hold in the 2-category `U` of a Cartan datum. -/
theorem bubbleSlide (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hQ₀ : ∀ i, Q i i = 0)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (ht : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))
    (i j : I) (lam : X) : BubbleSlide α (uRel Q h c α) i j lam := by
  rcases eq_or_ne i j with rfl | hij
  · exact bubbleSlide_self (hQ₀ i) lam
  refine bubbleSlide_of_operators (fun B hB => ?_) fun B hB => ?_
  · have h1 := Spanning.bubbleSlide (R := uRel Q h c α) C hα hQ₀ hQsymm hQ ht lam [] i (1, j) []
      B hB
    rwa [Spanning.ZdotL_E] at h1
  · obtain ⟨n, rfl | rfl⟩ := hB
    · exact exists_adjoin_of_mem_slideAlg (fun T hT =>
        Spanning.P_mul_comm_of_mem_adjoin_bubAt lam [] i [(1, j)] (Algebra.subset_adjoin hT))
        (ZbubCW_right_mem_slideAlg_of_ne C hα hQsymm hQ ht lam [] hij n [])
        fun f => (Spanning.isSpanOp_bubCW lam i n).sees [(1, j)] [] f
    · exact exists_adjoin_of_mem_slideAlg (fun T hT =>
        Spanning.P_mul_comm_of_mem_adjoin_bubAt lam [] i [(1, j)] (Algebra.subset_adjoin hT))
        (ZbubCCW_right_mem_slideAlg_of_ne hQsymm lam [] hij n [])
        fun f => (Spanning.isSpanOp_bubCCW lam i n).sees [(1, j)] [] f

end Slide

end Published3
