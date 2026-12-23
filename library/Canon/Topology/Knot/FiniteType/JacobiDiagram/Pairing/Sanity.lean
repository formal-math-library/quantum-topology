import Canon.Topology.Knot.FiniteType.JacobiDiagram.Pairing

noncomputable section

open Classical
open JacobiDiagram (HalfEdge)

namespace JacobiDiagram.PairingSanity

variable (R : Type*) [CommRing R]

/-- The edge joining two distinct univalent half-edges `a`, `b`. -/
def edge {X : TangleSkeleton} {Y : Type*} (a b : HalfEdge X Y) (hab : a ≠ b)
    (ha : a.isInner = false) (hb : b.isInner = false) : JacobiDiagram X Y where
  ends := {a, b}
  pair e := if e = a then b else if e = b then a else e
  pair_pair e := by
    have hba := hab.symm
    by_cases h1 : e = a <;> by_cases h2 : e = b <;> simp_all
  pair_eq_self e := by
    have hba := hab.symm
    by_cases h1 : e = a <;> by_cases h2 : e = b <;> simp_all
  inner_mem v k k' h := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> simp [HalfEdge.isInner] at ha hb

/-- The empty diagram. -/
def emptyD {X : TangleSkeleton} {Y : Type*} : JacobiDiagram X Y where
  ends := ∅
  pair e := e
  pair_pair _ := rfl
  pair_eq_self e := iff_of_true rfl (Finset.notMem_empty e)
  inner_mem _ _ _ h := absurd h (Finset.notMem_empty _)

/-- The chord joining the points `s ≠ t` of the component `j`. -/
def footChord {X : TangleSkeleton} {Y : Type*} (j : Fin X.circles ⊕ Fin X.arcs) (s t : ℕ)
    (h : s ≠ t) : JacobiDiagram X Y :=
  edge (.foot j s) (.foot j t) (by simpa using h) rfl rfl

/-- The strut joining the legs `0` and `1` labelled `()`. -/
def legStrut {X : TangleSkeleton} : JacobiDiagram X Unit :=
  edge (.leg () 0) (.leg () 1) (by simp) rfl rfl

/-- The strut joining the legs `0` and `1` labelled `y`. -/
def strut {X : TangleSkeleton} {Y : Type*} (y : Y) : JacobiDiagram X Y :=
  edge (.leg y 0) (.leg y 1) (by simp) rfl rfl

/-- The arc of the one-strand skeleton. -/
def a0 : Fin (TangleSkeleton.linesCircles 1 0).circles ⊕
    Fin (TangleSkeleton.linesCircles 1 0).arcs :=
  .inr ⟨0, Nat.one_pos⟩

/-- The circle of the one-circle skeleton. -/
def c0 : Fin ((TangleSkeleton.twist 0).withCircles 1).circles := ⟨0, Nat.one_pos⟩

/-- The half-edges of the empty diagram. -/
theorem emptyD_ends {X : TangleSkeleton} {Y : Type*} : (emptyD : JacobiDiagram X Y).ends = ∅ :=
  rfl

/-- The empty diagram has no legs. -/
theorem emptyD_legIndices {X : TangleSkeleton} {Y : Type*} (y : Y) :
    (emptyD : JacobiDiagram X Y).legIndices y = ∅ := by
  ext n; simp [legIndices, emptyD]

/-- The empty diagram has bound `0`. -/
theorem emptyD_bound {X : TangleSkeleton} {Y : Type*} : (emptyD : JacobiDiagram X Y).indexBound = 0 := by
  simp [JacobiDiagram.indexBound, emptyD]

/-- The strut has legs. -/
theorem legStrut_legIndices_ne {X : TangleSkeleton} : (legStrut (X := X)).legIndices () ≠ ∅ := by
  intro h
  have : (0 : ℕ) ∈ (legStrut (X := X)).legIndices () := by
    simp [legIndices, legStrut, edge]
  simp [h] at this

/-- `pair` maps the half-edges of `D` to half-edges of `D`. -/
theorem pair_mem {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) {x : HalfEdge X Y}
    (hx : x ∈ D.ends) : D.pair x ∈ D.ends := by
  by_contra h
  have := (D.pair_eq_self (D.pair x)).2 h
  rw [D.pair_pair] at this
  exact (D.pair_eq_self x).1 this.symm hx

/-- `ofPairing` of the half-edges and pairing of a diagram `T` is `T`. -/
theorem ofPairing_eq_single {X : TangleSkeleton} {Y : Type*} {E : Finset (HalfEdge X Y)}
    {p : HalfEdge X Y → HalfEdge X Y} (T : JacobiDiagram X Y) (hT : T.ends = E)
    (hp : ∀ e ∈ E, T.pair e = p e) : ofPairing R E p = .single T 1 := by
  have h : ∃ D : JacobiDiagram X Y, D.ends = E ∧ ∀ e ∈ E, D.pair e = p e := ⟨T, hT, hp⟩
  rw [ofPairing, dif_pos h]
  congr 1
  obtain ⟨h1, h2⟩ := h.choose_spec
  refine JacobiDiagram.ext (h1.trans hT.symm) (funext fun e => ?_)
  by_cases he : e ∈ E
  · rw [h2 e he, hp e he]
  · rw [(h.choose.pair_eq_self e).2 (by rwa [h1]), (T.pair_eq_self e).2 (by rwa [hT])]

/-- `transport` along a map injective on the half-edges is the renamed diagram. -/
theorem transport_eq_single {X X' : TangleSkeleton} {Y Y' : Type*}
    (f : HalfEdge X Y → HalfEdge X' Y') (D : JacobiDiagram X Y) (T : JacobiDiagram X' Y')
    (hinj : Set.InjOn f D.ends) (hT : T.ends = D.ends.image f)
    (hp : ∀ x ∈ D.ends, T.pair (f x) = f (D.pair x)) : transport R f D = .single T 1 := by
  have : Nonempty (HalfEdge X Y) := ⟨.inner 0 0⟩
  unfold transport
  refine ofPairing_eq_single R T hT fun e he => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
  rw [hinj.leftInvOn_invFunOn hx, hp x hx]

/-- `transport` along a map fixing the half-edges of `D` is `D`. -/
theorem transport_of_eqOn {X : TangleSkeleton} {Y : Type*} (f : HalfEdge X Y → HalfEdge X Y)
    (D : JacobiDiagram X Y) (hf : ∀ e ∈ D.ends, f e = e) : transport R f D = .single D 1 := by
  refine transport_eq_single R f D D (fun x hx y hy hxy => ?_) ?_ fun x hx => ?_
  · rwa [hf x hx, hf y hy] at hxy
  · ext e
    simp only [Finset.mem_image]
    exact ⟨fun he => ⟨e, he, hf e he⟩, by rintro ⟨x, hx, rfl⟩; rwa [hf x hx]⟩
  · rw [hf x hx, hf _ (pair_mem D hx)]

/-- From `a`, a relation stepping only `a → b → a` reaches only `a` and `b`. -/
theorem reflTransGen_two {α : Type*} {r : α → α → Prop} {a b c : α} (h : ∀ c, r a c → c = b)
    (h' : ∀ c, r b c → c = a) (hc : Relation.ReflTransGen r a c) : c = a ∨ c = b := by
  induction hc with
  | refl => exact Or.inl rfl
  | tail _ hs ih =>
    rcases ih with rfl | rfl
    · exact Or.inr (h _ hs)
    · exact Or.inl (h' _ hs)

/-- A sum over a finset with one element is its value there. -/
theorem sum_eq_of_subsingleton {ι M : Type*} [AddCommMonoid M] (s : Finset ι) (f : ι → M)
    (b : M) (hne : s.Nonempty) (hu : ∀ a ∈ s, ∀ a' ∈ s, a = a') (hf : ∀ a ∈ s, f a = b) :
    ∑ a ∈ s, f a = b := by
  obtain ⟨a, ha⟩ := hne
  rw [Finset.eq_singleton_iff_unique_mem.2 ⟨ha, fun a' ha' => hu a' ha' a ha⟩,
    Finset.sum_singleton, hf a ha]

/-- `juxtapose` with the empty diagram second carries `D` along its placement. -/
theorem juxtapose_emptyD {X X₁ X₂ : TangleSkeleton} {Y Y₁ Y₂ : Type*}
    (c₁ : Fin X₁.circles ⊕ Fin X₁.arcs → (Fin X.circles ⊕ Fin X.arcs) × ℕ) (g₁ : Y₁ → Y)
    (c₂ : Fin X₂.circles ⊕ Fin X₂.arcs → (Fin X.circles ⊕ Fin X.arcs) × ℕ) (g₂ : Y₂ → Y)
    (D : JacobiDiagram X₁ Y₁) (T : JacobiDiagram X Y)
    (hinj : Set.InjOn (HalfEdge.place c₁ g₁ D.indexBound D.indexBound) D.ends)
    (hT : ∀ e, e ∈ T.ends ↔ ∃ x ∈ D.ends, HalfEdge.place c₁ g₁ D.indexBound D.indexBound x = e)
    (hp : ∀ x ∈ D.ends, T.pair (HalfEdge.place c₁ g₁ D.indexBound D.indexBound x) =
      HalfEdge.place c₁ g₁ D.indexBound D.indexBound (D.pair x)) :
    juxtapose R c₁ g₁ c₂ g₂ (.single D 1) (.single emptyD 1) = .single T 1 := by
  have : Nonempty (HalfEdge X₁ Y₁) := ⟨.inner 0 0⟩
  simp only [juxtapose, Finsupp.linearCombination_single, one_smul, emptyD_bound, add_zero,
    emptyD_ends, Finset.image_empty, Finset.union_empty]
  refine ofPairing_eq_single R T (Finset.ext fun e => by rw [Finset.mem_image]; exact hT e)
    fun e he => ?_
  rw [if_pos he]
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
  rw [hinj.leftInvOn_invFunOn hx, hp x hx]

/-- Placing a chord on the points `0, 1` of `j` as the piece of rank `r` of `c₁ j`, with `N` the
bound, puts it on the points `r N, r N + 1`: catches pieces placed at a wrong rank.
Catalogue: qt-con-product-pairing-on-tangle-diagram-spaces. -/
theorem juxtapose_footChord {X X₁ X₂ : TangleSkeleton} {Y Y₁ Y₂ : Type*}
    (c₁ : Fin X₁.circles ⊕ Fin X₁.arcs → (Fin X.circles ⊕ Fin X.arcs) × ℕ) (g₁ : Y₁ → Y)
    (c₂ : Fin X₂.circles ⊕ Fin X₂.arcs → (Fin X.circles ⊕ Fin X.arcs) × ℕ) (g₂ : Y₂ → Y)
    (j : Fin X₁.circles ⊕ Fin X₁.arcs) (N : ℕ)
    (hN : (footChord (Y := Y₁) j 0 1 zero_ne_one).indexBound = N)
    (h : (c₁ j).2 * N + 0 ≠ (c₁ j).2 * N + 1) :
    juxtapose R c₁ g₁ c₂ g₂ (.single (footChord j 0 1 zero_ne_one) 1) (.single emptyD 1) =
      .single (footChord (c₁ j).1 ((c₁ j).2 * N + 0) ((c₁ j).2 * N + 1) h) 1 := by
  subst hN
  apply juxtapose_emptyD
  · intro x hx y hy hxy
    simp only [footChord, edge, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [HalfEdge.place]
  · intro e
    constructor
    · intro he
      simp only [footChord, edge, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      exacts [⟨.foot j 0, by simp [footChord, edge], rfl⟩,
        ⟨.foot j 1, by simp [footChord, edge], rfl⟩]
    · rintro ⟨x, hx, rfl⟩
      simp only [footChord, edge, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl <;> simp [HalfEdge.place]
  · intro x hx
    simp only [footChord, edge, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [footChord, edge, HalfEdge.place]

/-- The bound of a chord on the points `0, 1` is `2`: catches a bound that is not past every
position (a later piece would collide with this one).
Catalogue: qt-con-pullback-of-a-jacobi-diagram-under-a-covering-map. -/
theorem bound_footChord {X : TangleSkeleton} {Y : Type*} (j : Fin X.circles ⊕ Fin X.arcs) :
    (footChord (Y := Y) j 0 1 zero_ne_one).indexBound = 2 := by
  simp [JacobiDiagram.indexBound, footChord, edge]

/-- The half-edges of the strut. -/
theorem legStrut_ends {X : TangleSkeleton} : (legStrut (X := X)).ends = {.leg () 0, .leg () 1} := by
  ext e; simp [legStrut, edge]

/-- The legs of the strut are `0` and `1`. -/
theorem legStrut_legIndices {X : TangleSkeleton} : (legStrut (X := X)).legIndices () = {0, 1} := by
  ext n; simp [legIndices, legStrut, edge]

/-- The strut has bound `2`. -/
theorem legStrut_bound {X : TangleSkeleton} : (legStrut (X := X)).indexBound = 2 := by
  simp [JacobiDiagram.indexBound, legStrut, edge]

/-- `pair` of a half-edge outside `D` is not a change. -/
theorem mem_of_pair_ne {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y)
    {x : HalfEdge X Y} (h : D.pair x ≠ x) : x ∈ D.ends := by
  by_contra hx; exact h ((D.pair_eq_self x).2 hx)

/-- The empty diagram first is a left unit of `juxtapose` when `D` keeps its components at rank
`0`: catches a product forgetting the second diagram, or shifting it.
Catalogue: qt-con-product-pairing-on-tangle-diagram-spaces. -/
theorem juxtapose_emptyD_left {X X₁ : TangleSkeleton} {Y Y₁ : Type*}
    (c₁ : Fin X₁.circles ⊕ Fin X₁.arcs → (Fin X.circles ⊕ Fin X.arcs) × ℕ) (g₁ : Y₁ → Y)
    (D : JacobiDiagram X Y) :
    juxtapose R c₁ g₁ (fun j => (j, 0)) id (.single emptyD 1) (.single D 1) = .single D 1 := by
  have : Nonempty (HalfEdge X Y) := ⟨.inner 0 0⟩
  have hf : HalfEdge.place (fun j => (j, 0)) id D.indexBound 0 = (id : HalfEdge X Y → _) :=
    funext fun x => by cases x <;> simp [HalfEdge.place]
  simp only [juxtapose, Finsupp.linearCombination_single, one_smul, emptyD_bound,
    zero_add, emptyD_ends, Finset.image_empty, Finset.empty_union, Finset.notMem_empty,
    ↓reduceIte, hf]
  refine ofPairing_eq_single R D (by simp) fun e he => ?_
  have he' : e ∈ D.ends := by simpa using he
  have := (Set.injOn_id (↑D.ends : Set (HalfEdge X Y))).leftInvOn_invFunOn he'
  simp only [id] at this ⊢
  rw [this]

/-- The empty diagram beside the empty diagram is the empty diagram: catches a pairing that
renames or drops the unit.
Catalogue: qt-con-tensor-product-pairing-on-tangle-diagram-spaces. -/
theorem tensorPairing_emptyD {X₁ X₂ : TangleSkeleton} {Y : Type*} :
    tensorPairing R (X₁ := X₁) (X₂ := X₂) (.single (emptyD (Y := Y)) 1) (.single emptyD 1) =
      .single emptyD 1 :=
  juxtapose_emptyD R _ _ _ _ _ _ (by simp [emptyD]) (by simp [emptyD]) (by simp [emptyD])

/-- A chord on the component `j` of `X₁` lands on the component `castAdd j` of `X₁ ⊗ X₂` (the left
factor), at its own positions: catches the factors placed in the other order.
Catalogue: qt-con-tensor-product-pairing-on-tangle-diagram-spaces. -/
theorem tensorPairing_footChord {X₁ X₂ : TangleSkeleton} {Y : Type*}
    (j : Fin X₁.circles ⊕ Fin X₁.arcs) :
    tensorPairing R (X₂ := X₂) (.single (footChord (Y := Y) j 0 1 zero_ne_one) 1)
      (.single emptyD 1) =
      .single (footChord (Sum.map (Fin.castAdd X₂.circles) (Fin.castAdd X₂.arcs) j) 0 1
        zero_ne_one) 1 :=
  juxtapose_footChord R _ _ _ _ j 2 (bound_footChord j) (by simp)

/-- A strut between two `y`-legs is one `y`-edge, not two: catches an edge recorded by its leg
(or as `s(e, e)`) instead of by its two ends.
Catalogue: qt-not-y-edge. -/
theorem yEdges_legStrut {X : TangleSkeleton} : (yEdges (legStrut (X := X)) ()).card = 1 := by
  have : yEdges (legStrut (X := X)) () = {s(.leg () 0, .leg () 1)} := by
    ext z
    simp only [yEdges, legStrut, edge, Finset.mem_image, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨e, ⟨he, -⟩, rfl⟩
      rcases he with rfl | rfl <;> simp [Sym2.eq_swap]
    · rintro rfl
      exact ⟨_, ⟨Or.inl rfl, 0, rfl⟩, by simp⟩
  rw [this, Finset.card_singleton]

/-- A chord between two points of the skeleton has no `y`-edge: catches `y`-edges taken to be
all edges with a univalent end (feet on `X` included).
Catalogue: qt-not-y-edge. -/
theorem yEdges_footChord {X : TangleSkeleton} (j : Fin X.circles ⊕ Fin X.arcs) :
    yEdges (footChord (Y := Unit) j 0 1 zero_ne_one) () = ∅ := by
  simp only [yEdges, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
  intro e he
  simp only [footChord, edge, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl <;> simp

/-- The edges from the points `0, 1` of `↑` to the circled legs `0, 1`. -/
def linkD : JacobiDiagram (.linesCircles 1 0) (Empty ⊕ Unit) where
  ends := {.foot a0 0, .leg (.inr ()) 0, .foot a0 1, .leg (.inr ()) 1}
  pair e := if e = .foot a0 0 then .leg (.inr ()) 0 else if e = .leg (.inr ()) 0 then .foot a0 0
    else if e = .foot a0 1 then .leg (.inr ()) 1 else if e = .leg (.inr ()) 1 then .foot a0 1
    else e
  pair_pair e := by
    by_cases h1 : e = .foot a0 0 <;> by_cases h2 : e = .leg (.inr ()) 0 <;>
      by_cases h3 : e = .foot a0 1 <;> by_cases h4 : e = .leg (.inr ()) 1 <;> simp_all
  pair_eq_self e := by
    by_cases h1 : e = .foot a0 0 <;> by_cases h2 : e = .leg (.inr ()) 0 <;>
      by_cases h3 : e = .foot a0 1 <;> by_cases h4 : e = .leg (.inr ()) 1 <;> simp_all
  inner_mem v k k' h := by simp at h

/-- `D · D'` places `D` on top of `D'`: a chord of `D` on `↑x₁` goes on the points `2, 3`, above
the positions of `D'`: catches the opposite stacking order.
Catalogue: qt-def-stacking-product-d-d-on-a-x1-xn-x. -/
theorem stackProduct_footChord :
    stackProduct R (X := .linesCircles 1 0) (Y := Empty) (n := 1)
      (Function.Embedding.refl (Fin 1)) (.single (footChord a0 0 1 zero_ne_one) 1)
      (.single emptyD 1) = .single (footChord a0 2 3 (by decide)) 1 :=
  juxtapose_footChord R _ _ _ _ a0 2 (bound_footChord a0) (by decide)

/-- The empty diagram on the strands is a left unit: `1 · D' = D'`, names and positions kept:
catches `D'` shifted (placed at a positive rank or renamed).
Catalogue: qt-def-stacking-product-d-d-on-a-x1-xn-x. -/
theorem stackProduct_emptyD_left {X : TangleSkeleton} {Y : Type*} {n : ℕ}
    (ι : Fin n ↪ Fin X.arcs) (D : JacobiDiagram X Y) :
    stackProduct R ι (.single emptyD 1) (.single D 1) = .single D 1 := by
  have : Nonempty (HalfEdge X Y) := ⟨.inner 0 0⟩
  have hf : HalfEdge.place (fun j => (j, 0)) id D.indexBound 0 = (id : HalfEdge X Y → _) :=
    funext fun x => by cases x <;> simp [HalfEdge.place]
  simp only [stackProduct, juxtapose, Finsupp.linearCombination_single, one_smul, emptyD_bound,
    zero_add, emptyD_ends, Finset.image_empty, Finset.empty_union, Finset.notMem_empty,
    ↓reduceIte, hf]
  refine ofPairing_eq_single R D (by simp) fun e he => ?_
  have he' : e ∈ D.ends := by simpa using he
  have := (Set.injOn_id (↑D.ends : Set (HalfEdge X Y))).leftInvOn_invFunOn he'
  simp only [id] at this ⊢
  rw [this]

/-- A permutation of `ℕ` agreeing with `f` on a finite set where `f` is injective. -/
theorem exists_perm_eqOn (S : Finset ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f S) :
    ∃ π : Equiv.Perm ℕ, ∀ t ∈ S, π t = f t := by
  have : Finite {x | x ∈ S} := S.finite_toSet.to_subtype
  let e : {x // x ∈ S} ≃ {x // x ∈ S.image f} := Equiv.ofBijective
    (fun x => ⟨f x, Finset.mem_image_of_mem f x.2⟩)
    ⟨fun x y h => Subtype.ext (hf x.2 y.2 (congrArg Subtype.val h)), fun y => by
      obtain ⟨x, hx, hy⟩ := Finset.mem_image.1 y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩
  exact ⟨e.extendSubtype, fun t ht => by rw [Equiv.extendSubtype_apply_of_mem e t ht]; rfl⟩

/-- Every name of a half-edge of `D` is below `indexBound D`. -/
theorem lt_bound_inner {X : TangleSkeleton} {Y : Type*} {D : JacobiDiagram X Y} {v : ℕ}
    {k : Fin 3} (h : HalfEdge.inner v k ∈ D.ends) : v < D.indexBound := by
  have h' : v + 1 ≤ D.indexBound := by
    unfold JacobiDiagram.indexBound
    exact Finset.le_sup (f := fun e : HalfEdge X Y => match e with
      | .inner v _ => v + 1 | .leg _ n => n + 1 | .foot _ t => t + 1) h
  omega

/-- Every position of a foot of `D` is below `indexBound D`. -/
theorem lt_bound_foot {X : TangleSkeleton} {Y : Type*} {D : JacobiDiagram X Y}
    {j : Fin X.circles ⊕ Fin X.arcs} {t : ℕ} (h : HalfEdge.foot j t ∈ D.ends) : t < D.indexBound := by
  have h' : t + 1 ≤ D.indexBound := by
    unfold JacobiDiagram.indexBound
    exact Finset.le_sup (f := fun e : HalfEdge X Y => match e with
      | .inner v _ => v + 1 | .leg _ n => n + 1 | .foot _ t => t + 1) h
  omega

/-- The renaming of vertices, legs and positions by a permutation `π` of `ℕ`. -/
def namePerm {X : TangleSkeleton} {Y : Type*} (π : Equiv.Perm ℕ) : Equiv.Perm (HalfEdge X Y) where
  toFun
    | .inner v k => .inner (π v) k
    | .leg y n => .leg y (π n)
    | .foot j t => .foot j (π t)
  invFun
    | .inner v k => .inner (π.symm v) k
    | .leg y n => .leg y (π.symm n)
    | .foot j t => .foot j (π.symm t)
  left_inv := by rintro (_ | _ | _) <;> simp
  right_inv := by rintro (_ | _ | _) <;> simp

/-- `D` with its names renamed by `π`. -/
def renameNames {X : TangleSkeleton} {Y : Type*} (π : Equiv.Perm ℕ) (D : JacobiDiagram X Y) :
    JacobiDiagram X Y where
  ends := D.ends.map (namePerm π).toEmbedding
  pair x := namePerm π (D.pair ((namePerm π).symm x))
  pair_pair x := by simp only [Equiv.symm_apply_apply, D.pair_pair, Equiv.apply_symm_apply]
  pair_eq_self x := by
    rw [Finset.mem_map_equiv, ← D.pair_eq_self, ← Equiv.eq_symm_apply]
  inner_mem v k k' h := by
    rw [Finset.mem_map_equiv] at h ⊢
    exact D.inner_mem _ k k' h

/-- Renaming the names of `D` by `π`, increasing on its positions, is an isomorphism. -/
theorem isIso_renameNames {X : TangleSkeleton} {Y : Type*} (π : Equiv.Perm ℕ)
    (D : JacobiDiagram X Y) (hπ : StrictMonoOn π (Set.Iio D.indexBound)) :
    IsIso D (renameNames π D) := by
  refine ⟨namePerm π, fun e => by simp [renameNames], fun v => ⟨π v, 0, fun k => by
    simp [namePerm]⟩, fun y n => ⟨π n, rfl⟩, fun _ => π, fun j t => rfl,
    fun a s t hs ht hst => hπ (lt_bound_foot hs) (lt_bound_foot ht) hst,
    fun j s t u hs ht hu hst htu => Or.inl ⟨hπ (lt_bound_foot hs) (lt_bound_foot ht) hst,
      hπ (lt_bound_foot ht) (lt_bound_foot hu) htu⟩⟩

/-- A permutation of `ℕ` shifting `0, …, N - 1` by `N`. -/
theorem exists_perm_shift (N : ℕ) : ∃ π : Equiv.Perm ℕ, ∀ t < N, π t = t + N := by
  obtain ⟨π, hπ⟩ := exists_perm_eqOn (Finset.range N) (· + N) fun a _ b _ h => by simpa using h
  exact ⟨π, fun t ht => hπ t (Finset.mem_range.2 ht)⟩

/-- The right-unit law for the stacking product: `D · 1` has the class of `D` (the
product moves `D` to rank `1`, an order-preserving renaming). Catches a product whose unit is not
the empty diagram on the right (`D` dropped, or placed out of order).
Catalogue: qt-def-stacking-product-d-d-on-a-x1-xn-x. -/
theorem stack_emptyD_right_class {n : ℕ} (D : JacobiDiagram (.linesCircles n 0) Empty) :
    (Submodule.Quotient.mk (stackProduct R (X := .linesCircles n 0) (Y := Empty)
      (Function.Embedding.refl (Fin n)) (.single D 1) (.single emptyD 1)) :
        JacobiSpace R (.linesCircles n 0) Empty) = Submodule.Quotient.mk (.single D 1) := by
  obtain ⟨π, hπ⟩ := exists_perm_shift D.indexBound
  have hplace : ∀ x ∈ D.ends, HalfEdge.place
      (fun j : Fin (TangleSkeleton.linesCircles n 0).circles ⊕
        Fin (TangleSkeleton.linesCircles n 0).arcs =>
        j.elim Fin.elim0 fun i => (.inr ((Function.Embedding.refl (Fin n)) i), 1))
      (Empty.elim : Empty → Empty) D.indexBound D.indexBound x = namePerm π x := by
    rintro (⟨v, k⟩ | ⟨y, _⟩ | ⟨c | i, t⟩) hx
    · simp [HalfEdge.place, namePerm, hπ v (lt_bound_inner hx), add_comm]
    · exact y.elim
    · exact c.elim0
    · change HalfEdge.foot (Sum.inr i) (1 * D.indexBound + t) = HalfEdge.foot (Sum.inr i) (π t)
      rw [hπ t (lt_bound_foot hx), one_mul, add_comm]
  have hmono : StrictMonoOn π (Set.Iio D.indexBound) := fun s hs t ht hst => by
    rw [hπ s hs, hπ t ht]; omega
  have hT := juxtapose_emptyD R _ _ (fun j : Fin (TangleSkeleton.linesCircles n 0).circles ⊕
      Fin (TangleSkeleton.linesCircles n 0).arcs => (j, 0)) (id : Empty → Empty) D (renameNames π D)
    (fun x hx y hy hxy => (namePerm π).injective (by rwa [hplace x hx, hplace y hy] at hxy))
    (fun e => by
      simp only [renameNames, Finset.mem_map_equiv]
      constructor
      · intro he
        exact ⟨_, he, by rw [hplace _ he, Equiv.apply_symm_apply]⟩
      · rintro ⟨x, hx, rfl⟩
        rwa [hplace x hx, Equiv.symm_apply_apply])
    (fun x hx => by
      rw [hplace x hx, hplace _ (pair_mem D hx)]
      simp [renameNames])
  have hT' : stackProduct R (X := .linesCircles n 0) (Y := Empty)
      (Function.Embedding.refl (Fin n)) (.single D 1) (.single emptyD 1) =
      .single (renameNames π D) 1 := hT
  rw [hT']
  exact ((Submodule.Quotient.eq _).2 (Submodule.subset_span
    (Relator.iso (isIso_renameNames π D hmono)))).symm

/-- A diagram with an isolated chord is `0` in `A'(X)`.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem isolatedChord_eq_zero {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y)
    (h : D.HasIsolatedChord) :
    (Submodule.Quotient.mk (Submodule.Quotient.mk (.single D 1) : JacobiSpace R X Y) :
      FramingFreeJacobiSpace R X Y) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨D, h, rfl⟩)

/-- Without skeleton there is no isolated chord, so nothing is killed: struts between legs are
not framing relations. Catches framing relations taken to be the diagrams with a strut.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem framingRelations_twist_zero (Y : Type*) :
    JacobiSpace.framingRelations R (.twist 0) Y = ⊥ := by
  rw [JacobiSpace.framingRelations, Submodule.span_eq_bot]
  rintro _ ⟨D, ⟨j, -⟩, rfl⟩
  exact j.elim (fun i => i.elim0) (fun i => i.elim0)

/-- A renaming keeps the half-edges of the diagram. -/
theorem relabel_mem {X : TangleSkeleton} {Y : Type*} {σ : Equiv.Perm (HalfEdge X Y)}
    {D D' : JacobiDiagram X Y} (h : IsRelabel σ D D') (e : HalfEdge X Y) :
    σ e ∈ D'.ends ↔ e ∈ D.ends := by
  rw [← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, h, σ.apply_eq_iff_eq]

/-- `D` has a trivalent vertex. -/
def HasVertex {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) : Prop :=
  ∃ v, HalfEdge.inner v 0 ∈ D.ends

/-- A diagram isomorphic to one with a trivalent vertex has one. -/
theorem hasVertex_of_isIso {X : TangleSkeleton} {Y : Type*} {D D' : JacobiDiagram X Y}
    (h : IsIso D D') (hD : HasVertex D) : HasVertex D' := by
  obtain ⟨σ, hσ, hv, -⟩ := h
  obtain ⟨v, hv0⟩ := hD
  obtain ⟨w, r, hw⟩ := hv v
  refine ⟨w, D'.inner_mem w r 0 ?_⟩
  have := (relabel_mem hσ _).2 hv0
  rwa [hw, zero_add] at this

/-- A renaming fixing the slots `0` keeps having a trivalent vertex. -/
theorem hasVertex_relabel_iff {X : TangleSkeleton} {Y : Type*} {σ : Equiv.Perm (HalfEdge X Y)}
    {D D' : JacobiDiagram X Y} (h : IsRelabel σ D D') (hσ : ∀ v, σ (.inner v 0) = .inner v 0) :
    HasVertex D ↔ HasVertex D' :=
  ⟨fun ⟨v, hv⟩ => ⟨v, by rw [← hσ v]; exact (relabel_mem h _).2 hv⟩,
    fun ⟨v, hv⟩ => ⟨v, by rw [← relabel_mem h, hσ]; exact hv⟩⟩

/-- The weight system `1` on the diagrams without trivalent vertex, `0` on the others. -/
def noVertex (X : TangleSkeleton) (Y : Type*) : (JacobiDiagram X Y →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R fun D => if HasVertex D then 0 else 1

/-- `noVertex` on a diagram. -/
theorem noVertex_single {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) :
    noVertex R X Y (.single D 1) = if HasVertex D then 0 else 1 := by
  simp [noVertex]

/-- `noVertex` kills every relator (renaming, AS, IHX, STU). -/
theorem noVertex_relator {X : TangleSkeleton} {Y : Type*} {r : JacobiDiagram X Y →₀ R}
    (hr : Relator R true r) : noVertex R X Y r = 0 := by
  have fix1 : ∀ (a : ℕ) (k : Fin 3), k ≠ 0 → ∀ v,
      (HalfEdge.inner v 0 : HalfEdge X Y) ≠ HalfEdge.inner a k := fun a k hk v h =>
    hk (HalfEdge.inner.inj h).2.symm
  rcases hr with ⟨h⟩ | ⟨-, ⟨v, hv, hr⟩⟩ | ⟨-, ⟨u, w, huw, hp, h12, h23⟩⟩ |
    ⟨⟨v, j, t, t', -, hS0, -, hTU, -⟩⟩
  · rw [map_sub, noVertex_single, noVertex_single, if_congr (Iff.intro (hasVertex_of_isIso h)
      (hasVertex_of_isIso ((isoSetoid X Y).iseqv.symm h))) rfl rfl, sub_self]
  · have hσ : ∀ v', Equiv.swap (HalfEdge.inner v 1 : HalfEdge X Y) (.inner v 2) (.inner v' 0) =
        .inner v' 0 := fun v' => Equiv.swap_apply_of_ne_of_ne (fix1 _ _ (by decide) _)
          (fix1 _ _ (by decide) _)
    rw [map_add, noVertex_single, noVertex_single, if_pos ⟨v, hv⟩,
      if_pos ((hasVertex_relabel_iff hr hσ).1 ⟨v, hv⟩), add_zero]
  · have hσ : ∀ v', ((Equiv.swap (HalfEdge.inner u 1 : HalfEdge X Y) (.inner u 2) *
        Equiv.swap (HalfEdge.inner u 2) (HalfEdge.inner w 1) : Equiv.Perm (HalfEdge X Y)))
          (HalfEdge.inner v' 0) = HalfEdge.inner v' 0 := fun v' => by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (fix1 _ _ (by decide) _)
        (fix1 _ _ (by decide) _), Equiv.swap_apply_of_ne_of_ne (fix1 _ _ (by decide) _)
        (fix1 _ _ (by decide) _)]
    have h1 : HasVertex _ := ⟨u, mem_of_pair_ne _ (by
      rw [hp]; exact fun h => huw (HalfEdge.inner.inj h).1.symm)⟩
    have h2 := (hasVertex_relabel_iff h12 hσ).1 h1
    rw [map_add, map_add, noVertex_single, noVertex_single, noVertex_single, if_pos h1, if_pos h2,
      if_pos ((hasVertex_relabel_iff h23 hσ).1 h2), add_zero, add_zero]
  · have hσ : ∀ v', Equiv.swap (HalfEdge.foot j t : HalfEdge X Y) (.foot j t') (.inner v' 0) =
        .inner v' 0 := fun v' => Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
    rw [map_add, map_sub, noVertex_single, noVertex_single, noVertex_single,
      if_pos ⟨v, mem_of_pair_ne _ (by rw [hS0]; exact fun h => by cases h)⟩,
      if_congr (hasVertex_relabel_iff hTU hσ) rfl rfl, zero_sub, neg_add_cancel]

/-- An isolated chord on one interval is not `0` in `A(↑)` (it is `0` in `A'(↑)`): the weight system
`noVertex` is `1` on it and kills the relators. Catches framing relations imposed in `A(X)`.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem isolatedChord_ne_zero [Nontrivial R] :
    (footChord (X := .linesCircles 1 0) (Y := Empty) a0 0 1 zero_ne_one).HasIsolatedChord ∧
      (Submodule.Quotient.mk (.single (footChord a0 0 1 zero_ne_one) 1) :
        JacobiSpace R (.linesCircles 1 0) Empty) ≠ 0 := by
  refine ⟨⟨a0, 0, 1, zero_lt_one, by simp [footChord, edge], Or.inl fun s h1 h2 => by omega⟩,
    fun h => ?_⟩
  have hle : Submodule.span R {r : JacobiDiagram (.linesCircles 1 0) Empty →₀ R |
      Relator R true r} ≤ LinearMap.ker (noVertex R _ _) :=
    Submodule.span_le.2 fun r hr => LinearMap.mem_ker.2 (noVertex_relator R hr)
  have := hle ((Submodule.Quotient.mk_eq_zero _).1 h)
  rw [LinearMap.mem_ker, noVertex_single, if_neg] at this
  · exact one_ne_zero this
  · rintro ⟨v, hv⟩
    simp [footChord, edge] at hv

/-- The tripod of `B`, one vertex whose slot `k` is joined to the leg `k`. -/
def tripod : JacobiDiagram (.twist 0) Unit where
  ends := {.inner 0 0, .inner 0 1, .inner 0 2, .leg () 0, .leg () 1, .leg () 2}
  pair e := if e = .inner 0 0 then .leg () 0 else if e = .inner 0 1 then .leg () 1
    else if e = .inner 0 2 then .leg () 2 else if e = .leg () 0 then .inner 0 0
    else if e = .leg () 1 then .inner 0 1 else if e = .leg () 2 then .inner 0 2 else e
  pair_pair e := by
    by_cases h1 : e = .inner 0 0 <;> by_cases h2 : e = .inner 0 1 <;>
      by_cases h3 : e = .inner 0 2 <;> by_cases h4 : e = .leg () 0 <;>
      by_cases h5 : e = .leg () 1 <;> by_cases h6 : e = .leg () 2 <;> simp_all
  pair_eq_self e := by
    by_cases h1 : e = .inner 0 0 <;> by_cases h2 : e = .inner 0 1 <;>
      by_cases h3 : e = .inner 0 2 <;> by_cases h4 : e = .leg () 0 <;>
      by_cases h5 : e = .leg () 1 <;> by_cases h6 : e = .leg () 2 <;> simp_all
  inner_mem v k k' h := by
    simp only [Finset.mem_insert, Finset.mem_singleton, HalfEdge.inner.injEq, reduceCtorEq,
      or_false] at h ⊢
    obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ := h <;> fin_cases k' <;> simp

/-- The theta graph, the vertices `0` and `3` joined slot `k` to slot `k`. -/
def theta {Y : Type*} : JacobiDiagram (.twist 0) Y where
  ends := {.inner 0 0, .inner 0 1, .inner 0 2, .inner 3 0, .inner 3 1, .inner 3 2}
  pair e := if e = .inner 0 0 then .inner 3 0 else if e = .inner 0 1 then .inner 3 1
    else if e = .inner 0 2 then .inner 3 2 else if e = .inner 3 0 then .inner 0 0
    else if e = .inner 3 1 then .inner 0 1 else if e = .inner 3 2 then .inner 0 2 else e
  pair_pair e := by
    by_cases h1 : e = .inner 0 0 <;> by_cases h2 : e = .inner 0 1 <;>
      by_cases h3 : e = .inner 0 2 <;> by_cases h4 : e = .inner 3 0 <;>
      by_cases h5 : e = .inner 3 1 <;> by_cases h6 : e = .inner 3 2 <;> simp_all
  pair_eq_self e := by
    by_cases h1 : e = .inner 0 0 <;> by_cases h2 : e = .inner 0 1 <;>
      by_cases h3 : e = .inner 0 2 <;> by_cases h4 : e = .inner 3 0 <;>
      by_cases h5 : e = .inner 3 1 <;> by_cases h6 : e = .inner 3 2 <;> simp_all
  inner_mem v k k' h := by
    simp only [Finset.mem_insert, Finset.mem_singleton, HalfEdge.inner.injEq] at h ⊢
    obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ := h <;>
      fin_cases k' <;> simp

/-- The index of a slot or a leg (the strand of the theta graph it lies on). -/
def slotIdx : HalfEdge (.twist 0) Unit ⊕ HalfEdge (.twist 0) Unit → ℕ
  | .inl (.inner _ k) => k
  | .inr (.inner _ k) => k
  | .inl (.leg _ n) => n
  | .inr (.leg _ n) => n
  | _ => 0

/-- The identity matching of the three legs. -/
def M0 : Finset (ℕ × ℕ) := {(0, 0), (1, 1), (2, 2)}

/-- The half-edges of the tripod. -/
theorem tripod_ends {e : HalfEdge (.twist 0) Unit} :
    e ∈ tripod.ends ↔ (∃ k : Fin 3, e = .inner 0 k) ∨ ∃ k : Fin 3, e = .leg () k := by
  simp only [tripod, Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_succ,
    Fin.exists_fin_zero]
  constructor
  · rintro (h | h | h | h | h | h) <;> simp [h]
  · rintro ((h | h | h | h) | (h | h | h | h)) <;> simp_all

/-- The slot `k` of the tripod is joined to the leg `k`. -/
theorem tripod_pair_inner (k : Fin 3) : tripod.pair (.inner 0 k) = .leg () k := by
  fin_cases k <;> simp [tripod]

/-- The leg `k` of the tripod is joined to the slot `k`. -/
theorem tripod_pair_leg (k : Fin 3) : tripod.pair (.leg () k) = .inner 0 k := by
  fin_cases k <;> simp [tripod]

/-- The tripod has bound `3`. -/
theorem tripod_bound : tripod.indexBound = 3 := by
  simp [JacobiDiagram.indexBound, tripod]

/-- The theta graph joins the slot `k` of `0` to the slot `k` of `3`. -/
theorem theta_pair {Y : Type*} (k : Fin 3) :
    (theta : JacobiDiagram (.twist 0) Y).pair (.inner 0 k) = .inner 3 k ∧
      (theta : JacobiDiagram (.twist 0) Y).pair (.inner 3 k) = .inner 0 k := by
  fin_cases k <;> simp [theta]

/-- The half-edges of the theta graph. -/
theorem theta_ends {Y : Type*} {e : HalfEdge (.twist 0) Y} :
    e ∈ (theta : JacobiDiagram (.twist 0) Y).ends ↔
      ∃ k : Fin 3, e = .inner 0 k ∨ e = .inner 3 k := by
  simp only [theta, Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_succ,
    Fin.exists_fin_zero]
  constructor
  · rintro (h | h | h | h | h | h) <;> simp [h]
  · rintro ((h | h) | (h | h) | (h | h) | h) <;> simp_all

/-- The pairs `(k, k)` are in the identity matching. -/
theorem M0_mem (k : Fin 3) : ((k : ℕ), (k : ℕ)) ∈ M0 := by
  fin_cases k <;> simp [M0]

/-- The pairs of the identity matching. -/
theorem M0_cases {p : ℕ × ℕ} (hp : p ∈ M0) : ∃ k : Fin 3, p = ((k : ℕ), (k : ℕ)) := by
  simp only [M0, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- The tripod has the legs `0, 1, 2`. -/
theorem tripod_legIndices : tripod.legIndices () = {0, 1, 2} := by
  ext n
  refine Finset.mem_preimage.trans ?_
  rw [tripod_ends]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨k, h⟩ | ⟨k, h⟩)
    · cases h
    · simp only [HalfEdge.leg.injEq, true_and] at h
      subst h; fin_cases k <;> simp
  · rintro (rfl | rfl | rfl)
    exacts [Or.inr ⟨0, rfl⟩, Or.inr ⟨1, rfl⟩, Or.inr ⟨2, rfl⟩]

/-- A half-edge of `A(∅)` read in `B`. -/
def inclE : HalfEdge (.twist 0) Empty → HalfEdge (.twist 0) Unit
  | .inner v k => .inner v k
  | .leg y _ => y.elim
  | .foot j _ => j.elim Fin.elim0 Fin.elim0

/-- A half-edge of `B` read in `A(∅)`, as in `vacuumPart`. -/
def dropL : HalfEdge (.twist 0) Unit → HalfEdge (.twist 0) Empty
  | .inner v k => .inner v k
  | _ => .inner 0 0

/-- `dropL` undoes `inclE`. -/
theorem dropL_inclE (e : HalfEdge (.twist 0) Empty) : dropL (inclE e) = e := by
  rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
  · rfl
  · exact y.elim
  · exact j.elim Fin.elim0 Fin.elim0

/-- `inclE` undoes `dropL` on trivalent half-edges. -/
theorem inclE_dropL {e : HalfEdge (.twist 0) Unit} (h : e.isInner = true) :
    inclE (dropL e) = e := by
  rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
  · rfl
  · simp [HalfEdge.isInner] at h
  · simp [HalfEdge.isInner] at h

/-- `inclE` lands at trivalent half-edges. -/
theorem isInner_inclE (e : HalfEdge (.twist 0) Empty) : (inclE e).isInner = true := by
  rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
  · rfl
  · exact y.elim
  · exact j.elim Fin.elim0 Fin.elim0

/-- `inclE` is injective. -/
theorem inclE_injective : Function.Injective inclE :=
  Function.LeftInverse.injective dropL_inclE

/-- `D` has only trivalent half-edges. -/
def IsVac (D : JacobiDiagram (.twist 0) Unit) : Prop := ∀ e ∈ D.ends, e.isInner = true

/-- On the empty skeleton, no legs means only trivalent half-edges. -/
theorem legIndices_eq_empty_iff (D : JacobiDiagram (.twist 0) Unit) :
    D.legIndices () = ∅ ↔ IsVac D := by
  constructor
  · intro h e he
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
    · rfl
    · have : n ∈ D.legIndices () := Finset.mem_preimage.2 he
      rw [h] at this
      exact absurd this (Finset.notMem_empty n)
    · exact j.elim Fin.elim0 Fin.elim0
  · intro h
    refine Finset.eq_empty_of_forall_notMem fun n hn => ?_
    have := h _ (Finset.mem_preimage.1 hn)
    simp [HalfEdge.isInner] at this

/-- `pair` keeps a diagram with only trivalent half-edges among them. -/
theorem isInner_pair {D : JacobiDiagram (.twist 0) Unit} (hD : IsVac D)
    {e : HalfEdge (.twist 0) Unit} (he : e.isInner = true) : (D.pair e).isInner = true := by
  by_cases hm : e ∈ D.ends
  · exact hD _ (pair_mem D hm)
  · rwa [(D.pair_eq_self e).2 hm]

/-- A diagram of `B` without legs, read in `A(∅)`. -/
def unlabel (D : JacobiDiagram (.twist 0) Unit) (hD : IsVac D) :
    JacobiDiagram (.twist 0) Empty where
  ends := D.ends.image dropL
  pair e := dropL (D.pair (inclE e))
  pair_pair e := by
    rw [inclE_dropL (isInner_pair hD (isInner_inclE e)), D.pair_pair, dropL_inclE]
  pair_eq_self e := by
    have hmem : e ∈ D.ends.image dropL ↔ inclE e ∈ D.ends := by
      rw [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; rwa [inclE_dropL (hD x hx)]
      · exact fun h => ⟨_, h, dropL_inclE e⟩
    rw [hmem, ← D.pair_eq_self]
    constructor
    · intro h
      rw [← inclE_dropL (isInner_pair hD (isInner_inclE e)), h]
    · intro h; rw [h, dropL_inclE]
  inner_mem v k k' h := by
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 h
    rw [← inclE_dropL (hD x hx), hxe] at hx
    exact Finset.mem_image.2 ⟨_, D.inner_mem v k k' hx, rfl⟩

/-- The half-edges of `unlabel D`. -/
theorem mem_unlabel {D : JacobiDiagram (.twist 0) Unit} (hD : IsVac D)
    {e : HalfEdge (.twist 0) Empty} : e ∈ (unlabel D hD).ends ↔ inclE e ∈ D.ends := by
  show e ∈ D.ends.image dropL ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; rwa [inclE_dropL (hD x hx)]
  · exact fun h => ⟨_, h, dropL_inclE e⟩

/-- A relabelling `σ` of `B` lifting a relabelling `τ` of `A(∅)` keeps trivalent
half-edges trivalent and the others not. -/
theorem isInner_of_lift {σ : Equiv.Perm (HalfEdge (.twist 0) Unit)}
    {τ : Equiv.Perm (HalfEdge (.twist 0) Empty)} (hτ : ∀ e, inclE (τ e) = σ (inclE e))
    (e : HalfEdge (.twist 0) Unit) : (σ e).isInner = e.isInner := by
  rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
  · exact (congrArg HalfEdge.isInner (hτ (.inner v k))).symm.trans (isInner_inclE _)
  · cases hs : (σ (.leg y n)).isInner
    · rfl
    · exfalso
      have := hτ (τ.symm (dropL (σ (.leg y n))))
      rw [Equiv.apply_symm_apply, inclE_dropL hs] at this
      have h3 := isInner_inclE (τ.symm (dropL (σ (.leg y n))))
      rw [← σ.injective this] at h3
      simp [HalfEdge.isInner] at h3
  · exact j.elim Fin.elim0 Fin.elim0

/-- Relabelling keeps ⸢only trivalent half-edges⸣. -/
theorem isVac_iff {σ : Equiv.Perm (HalfEdge (.twist 0) Unit)}
    (hσ : ∀ e, (σ e).isInner = e.isInner) {D D' : JacobiDiagram (.twist 0) Unit}
    (h : IsRelabel σ D D') : IsVac D ↔ IsVac D' := by
  have hmem : ∀ e, σ e ∈ D'.ends ↔ e ∈ D.ends := fun e => by
    rw [← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, h, σ.apply_eq_iff_eq]
  constructor
  · intro hD e he
    rw [← σ.apply_symm_apply e, hσ]
    exact hD _ ((hmem _).1 (by rwa [σ.apply_symm_apply]))
  · intro hD e he
    rw [← hσ]
    exact hD _ ((hmem e).2 he)

/-- A relabelling of `B` lifting `τ` gives the relabelling `τ` of the diagrams read in
`A(∅)`. -/
theorem isRelabel_unlabel {σ : Equiv.Perm (HalfEdge (.twist 0) Unit)}
    {τ : Equiv.Perm (HalfEdge (.twist 0) Empty)} (hτ : ∀ e, inclE (τ e) = σ (inclE e))
    {D D' : JacobiDiagram (.twist 0) Unit} (h : IsRelabel σ D D') (hD : IsVac D)
    (hD' : IsVac D') : IsRelabel τ (unlabel D hD) (unlabel D' hD') := by
  intro e
  show dropL (D'.pair (inclE (τ e))) = τ (dropL (D.pair (inclE e)))
  apply inclE_injective
  have hi := isInner_pair hD (isInner_inclE e)
  rw [hτ, h, hτ (dropL (D.pair (inclE e))), inclE_dropL hi,
    inclE_dropL (by rw [isInner_of_lift hτ]; exact hi)]

/-- The relabelling of `A(∅)` induced by a relabelling of `B` keeping trivalent
half-edges trivalent. -/
def liftPerm (σ : Equiv.Perm (HalfEdge (.twist 0) Unit)) (hσ : ∀ e, (σ e).isInner = e.isInner) :
    Equiv.Perm (HalfEdge (.twist 0) Empty) where
  toFun e := dropL (σ (inclE e))
  invFun e := dropL (σ.symm (inclE e))
  left_inv e := by
    show dropL (σ.symm (inclE (dropL (σ (inclE e))))) = e
    rw [inclE_dropL (by rw [hσ]; exact isInner_inclE e), Equiv.symm_apply_apply, dropL_inclE]
  right_inv e := by
    have : (σ.symm (inclE e)).isInner = true := by
      rw [← hσ, Equiv.apply_symm_apply]; exact isInner_inclE e
    show dropL (σ (inclE (dropL (σ.symm (inclE e))))) = e
    rw [inclE_dropL this, Equiv.apply_symm_apply, dropL_inclE]

/-- `liftPerm σ` lifts to `σ`. -/
theorem inclE_liftPerm (σ : Equiv.Perm (HalfEdge (.twist 0) Unit))
    (hσ : ∀ e, (σ e).isInner = e.isInner) (e : HalfEdge (.twist 0) Empty) :
    inclE (liftPerm σ hσ e) = σ (inclE e) :=
  inclE_dropL (by rw [hσ]; exact isInner_inclE e)

/-- A swap of two trivalent half-edges of `A(∅)` lifts to the same swap in `B`. -/
theorem inclE_swap (a b e : HalfEdge (.twist 0) Empty) :
    inclE (Equiv.swap a b e) = Equiv.swap (inclE a) (inclE b) (inclE e) :=
  inclE_injective.map_swap a b e

/-- A cover has at least one sheet over each component: catches a ⸢cover⸣ allowing `0` sheets.
Catalogue: qt-con-pullback-of-a-jacobi-diagram-under-a-covering-map. -/
theorem sheets_ne_zero {X' X : TangleSkeleton} (φ : SkeletonCover X' X)
    (j : Fin X'.circles ⊕ Fin X'.arcs) : φ.sheets j ≠ 0 :=
  (φ.sheets_pos j).ne'

/-- A diagram without points on the skeleton is its own pull-back, along any covering: catches
lifts chosen for every half-edge rather than for the feet.
Catalogue: qt-con-pullback-of-a-jacobi-diagram-under-a-covering-map. -/
theorem pullback_strut {X' X : TangleSkeleton} {Y : Type*} (φ : SkeletonCover X' X) (y : Y) :
    φ.pullback R (.single (strut (X := X) y) 1) = .single (strut (X := X') y) 1 := by
  rw [SkeletonCover.pullback, Finsupp.linearCombination_single, one_smul]
  dsimp only
  have hF : ((strut (X := X) y).ends.filter fun e => ∃ j t, e = .foot j t) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro e he
    simp only [strut, edge, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp
  rw [hF, Finset.pi_empty, Finset.sum_singleton]
  refine transport_eq_single R _ _ _ (fun x hx y hy hxy => ?_) ?_ fun x hx => ?_
  · simp only [strut, edge, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
  · simp [strut, edge]
  · simp only [strut, edge, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [strut, edge]

/-- Pull-back along a one-sheeted cover by the identity fixes every diagram: catches an
off-by-one in the sheets (`s ≤ sheets`), a position formula not fixing sheet `0`, and a renaming.
Catalogue: qt-con-pullback-of-a-jacobi-diagram-under-a-covering-map. -/
theorem pullback_of_sheets_eq_one {X : TangleSkeleton} {Y : Type*} (φ : SkeletonCover X X)
    (hb : ∀ j, φ.base j = j) (hs : ∀ j, φ.sheets j = 1) (D : JacobiDiagram X Y) :
    φ.pullback R (.single D 1) = .single D 1 := by
  rw [SkeletonCover.pullback, Finsupp.linearCombination_single, one_smul]
  dsimp only
  refine sum_eq_of_subsingleton _ _ _ (Finset.pi_nonempty.2 fun e he => ?_)
    (fun l hl l' hl' => funext fun e => funext fun he => ?_) fun l hl => transport_of_eqOn R _ D ?_
  · obtain ⟨-, j, t, rfl⟩ := Finset.mem_filter.1 he
    refine ⟨(j, 0), ?_⟩
    have h0 : 0 < Finset.univ.sup φ.sheets :=
      lt_of_lt_of_le (by rw [hs j]; exact one_pos) (Finset.le_sup (Finset.mem_univ j))
    simp [hb, hs, h0]
  · obtain ⟨-, j, t, rfl⟩ := Finset.mem_filter.1 he
    have h1 := Finset.mem_pi.1 hl _ he
    have h2 := Finset.mem_pi.1 hl' _ he
    simp only [Finset.mem_filter, hb, hs, Nat.lt_one_iff] at h1 h2
    exact Prod.ext (h1.2.1.trans h2.2.1.symm) (h1.2.2.trans h2.2.2.symm)
  · rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) he
    · rfl
    · rfl
    dsimp only
    split_ifs with h
    · have h1 := Finset.mem_pi.1 hl _ h
      simp only [Finset.mem_filter, hb, hs, Nat.lt_one_iff] at h1
      rw [h1.2.1, h1.2.2, zero_mul, zero_add]
    · exact absurd (Finset.mem_filter.2 ⟨he, j, t, rfl⟩) h

/-- `ψ_x^{(1)}`, the pull-back along the `1`-fold connected cover, is the identity.
Catalogue: qt-con-operator-x-n-pull-back-of-the-n-fold-connected-cover. -/
theorem pullback_connected_one {X : TangleSkeleton} {Y : Type*} (x : Fin X.circles)
    (D : JacobiDiagram X Y) :
    (SkeletonCover.connected X x 1 one_pos).pullback R (.single D 1) = .single D 1 :=
  pullback_of_sheets_eq_one R _ (fun _ => rfl) (fun j => by simp [SkeletonCover.connected]) D

/-- The `n`-fold connected cover of `x` has `n` sheets over `x` and one over every other
component: catches every circle covered `n` times.
Catalogue: qt-con-operator-x-n-pull-back-of-the-n-fold-connected-cover. -/
theorem connected_sheets (X : TangleSkeleton) (x : Fin X.circles) (n : ℕ) (hn : 0 < n) :
    (SkeletonCover.connected X x n hn).sheets (.inl x) = n ∧
      (∀ x' ≠ x, (SkeletonCover.connected X x n hn).sheets (.inl x') = 1) ∧
      ∀ a, (SkeletonCover.connected X x n hn).sheets (.inr a) = 1 := by
  refine ⟨if_pos rfl, fun x' hx' => if_neg ?_, (SkeletonCover.connected X x n hn).sheets_arc⟩
  exact fun h => hx' (Sum.inl_injective h)

/-- The connected double cover of a circle (Bar-Natan–Le–Thurston §3.4, `ψ^{(n)}` along the
`n`-fold connected cover, `n = 2`): one circle (no arcs, the `0` of `twist 0`) covered twice by
one circle.
Catalogue: qt-con-pullback-of-a-jacobi-diagram-under-a-covering-map.
Catalogue: qt-con-operator-x-n-pull-back-of-the-n-fold-connected-cover. -/
def connectedDoubleCover : SkeletonCover ((TangleSkeleton.twist 0).withCircles 1)
    ((TangleSkeleton.twist 0).withCircles 1) :=
  SkeletonCover.connected _ c0 2 two_pos

/-- The chord on the points `2 s₁, 2 s₂ + 1` of the circle. -/
def liftChord (s₁ s₂ : ℕ) : JacobiDiagram ((TangleSkeleton.twist 0).withCircles 1) Empty :=
  footChord (.inl c0) (s₁ * 2) (s₂ * 2 + 1) (by omega)

/-- The sheet `p.1` for the foot at position `0`, `p.2` for the others. -/
def sheetOf {X : TangleSkeleton} (p : ℕ × ℕ) : HalfEdge X Empty → ℕ
  | .foot _ 0 => p.1
  | _ => p.2

/-- `ψ^{(2)}` on a circle, the pull-back along the connected double cover, lifts each foot of the
chord on the points `0, 1` to one of its two preimages: the four chords on `(0, 1)`, `(0, 3)`,
`(2, 1)`, `(2, 3)`. Catches every foot lifted to sheet `0` only, or lifts to one sheet each.
Catalogue: qt-con-operator-x-n-pull-back-of-the-n-fold-connected-cover.
Catalogue: qt-con-pullback-of-a-jacobi-diagram-under-a-covering-map. -/
theorem connectedDoubleCover_pullback_chord :
    connectedDoubleCover.pullback R (.single (footChord (Y := Empty) (.inl c0) 0 1 zero_ne_one) 1) =
      .single (footChord (.inl c0) 0 1 (by decide)) 1 +
        .single (footChord (.inl c0) 0 3 (by decide)) 1 +
        .single (footChord (.inl c0) 2 1 (by decide)) 1 +
        .single (footChord (.inl c0) 2 3 (by decide)) 1 := by
  have key : connectedDoubleCover.pullback R
      (.single (footChord (Y := Empty) (.inl c0) 0 1 zero_ne_one) 1) =
      ∑ p ∈ Finset.range 2 ×ˢ Finset.range 2, .single (liftChord p.1 p.2) 1 := by
    rw [SkeletonCover.pullback, Finsupp.linearCombination_single, one_smul]
    dsimp only
    let _ : DecidableEq Empty := fun a b => Classical.propDecidable (a = b)
    have hcomp : ∀ x : Fin ((TangleSkeleton.twist 0).withCircles 1).circles ⊕
        Fin ((TangleSkeleton.twist 0).withCircles 1).arcs, x = .inl c0 := by
      rintro (x | x)
      · exact congrArg Sum.inl (Fin.ext (Nat.lt_one_iff.1 x.2))
      · exact x.elim0
    have hs2 : connectedDoubleCover.sheets (.inl c0) = 2 := by
      simp [connectedDoubleCover, SkeletonCover.connected]
    have hsup : 2 ≤ Finset.univ.sup connectedDoubleCover.sheets :=
      hs2 ▸ Finset.le_sup (Finset.mem_univ _)
    have hle : ∀ x, connectedDoubleCover.sheets x ≤ 2 := fun x => by rw [hcomp x, hs2]
    set D := footChord (Y := Empty) (.inl c0) 0 1 zero_ne_one with hD
    set F := D.ends.filter fun e => ∃ j t, e = .foot j t with hF
    have haF : (HalfEdge.foot (.inl c0) 0 : HalfEdge _ Empty) ∈ F :=
      Finset.mem_filter.2 ⟨by simp [hD, footChord, edge], _, _, rfl⟩
    have hbF : (HalfEdge.foot (.inl c0) 1 : HalfEdge _ Empty) ∈ F :=
      Finset.mem_filter.2 ⟨by simp [hD, footChord, edge], _, _, rfl⟩
    have hFab : ∀ e ∈ F, e = .foot (.inl c0) 0 ∨ e = .foot (.inl c0) 1 := fun e he => by
      have := (Finset.mem_filter.1 he).1
      simp only [hD, footChord, edge, Finset.mem_insert, Finset.mem_singleton] at this
      exact this
    have hab : (HalfEdge.foot (.inl c0) 0 : HalfEdge ((TangleSkeleton.twist 0).withCircles 1)
      Empty) ≠ .foot (.inl c0) 1 := by simp
    refine Finset.sum_bij' (fun l _ => ((l _ haF).2, (l _ hbF).2))
      (fun p _ e _ => (.inl c0, sheetOf p e)) ?_ ?_ ?_ ?_ ?_
    · intro l hl
      have h1 := Finset.mem_filter.1 (Finset.mem_pi.1 hl _ haF)
      have h2 := Finset.mem_filter.1 (Finset.mem_pi.1 hl _ hbF)
      simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨lt_of_lt_of_le h1.2.2 (hle _), lt_of_lt_of_le h2.2.2 (hle _)⟩
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      refine Finset.mem_pi.2 fun e he => ?_
      rcases hFab e he with rfl | rfl
      · have : sheetOf p (.foot (.inl c0) 0 : HalfEdge ((TangleSkeleton.twist 0).withCircles 1)
          Empty) = p.1 := rfl
        rw [this]
        refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _,
          Finset.mem_range.2 (by omega)⟩, rfl, by rw [hs2]; exact hp.1⟩
      · have : sheetOf p (.foot (.inl c0) 1 : HalfEdge ((TangleSkeleton.twist 0).withCircles 1)
          Empty) = p.2 := rfl
        rw [this]
        refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _,
          Finset.mem_range.2 (by omega)⟩, rfl, by rw [hs2]; exact hp.2⟩
    · intro l hl
      funext e he
      rcases hFab e he with rfl | rfl
      · exact Prod.ext (hcomp _).symm rfl
      · exact Prod.ext (hcomp _).symm rfl
    · intro p hp
      rfl
    · intro l hl
      have hD2 : D.indexBound = 2 := bound_footChord _
      have hDab : ∀ e ∈ D.ends, e = .foot (.inl c0) 0 ∨ e = .foot (.inl c0) 1 := fun e he => by
        simpa only [hD, footChord, edge, Finset.mem_insert, Finset.mem_singleton] using he
      have h1 := hcomp (l _ haF).1
      have h2 := hcomp (l _ hbF).1
      refine transport_eq_single R _ D _ ?_ ?_ ?_
      · intro x hx y hy hxy
        rcases hDab x hx with rfl | rfl <;> rcases hDab y hy with rfl | rfl
        · rfl
        · simp only [dif_pos haF, dif_pos hbF, hD2] at hxy
          exact absurd (HalfEdge.foot.inj hxy).2 (by omega)
        · simp only [dif_pos haF, dif_pos hbF, hD2] at hxy
          exact absurd (HalfEdge.foot.inj hxy).2 (by omega)
        · rfl
      · rw [show D.ends = {.foot (.inl c0) 0, .foot (.inl c0) 1} from rfl, Finset.image_insert,
          Finset.image_singleton]
        simp only [dif_pos haF, dif_pos hbF, hD2, h1, h2, add_zero]
        rfl
      · intro x hx
        have hpa : D.pair (.foot (.inl c0) 0) = .foot (.inl c0) 1 := by simp [hD, footChord, edge]
        have hpb : D.pair (.foot (.inl c0) 1) = .foot (.inl c0) 0 := by simp [hD, footChord, edge]
        rcases hDab x hx with rfl | rfl
        · rw [hpa]
          simp [footChord, edge, liftChord, dif_pos haF, dif_pos hbF, hD2, h1, h2]
        · rw [hpb]
          simp [footChord, edge, liftChord, dif_pos haF, dif_pos hbF, hD2, h1, h2]
  rw [key, Finset.sum_product]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, liftChord]
  abel

/-- Two circles over one circle, one sheet each (the disconnected double cover). -/
def disconnectedDoubleCover :
    SkeletonCover ((TangleSkeleton.twist 0).withCircles 2) ((TangleSkeleton.twist 0).withCircles 1)
    where
  base j := j.elim (fun _ => .inl c0) fun a => .inr a
  sheets _ := 1
  sheets_pos _ := by simp
  isLeft_base := by rintro (j | j) <;> rfl
  sheets_arc _ := rfl
  base_surjective := by
    rintro (b | b)
    · exact ⟨.inl ⟨0, by decide⟩, congrArg Sum.inl (@Subsingleton.elim (Fin 1) _ _ _)⟩
    · exact b.elim0

/-- Two one-sheeted circles over a circle are its disconnected double cover.
Catalogue: qt-con-coproduct-pull-back-of-the-n-fold-disconnected-cover. -/
theorem disconnectedDoubleCover_isDisconnected :
    disconnectedDoubleCover.IsDisconnected (.inl c0) 2 := by
  refine ⟨fun _ => rfl, ?_⟩
  decide

/-- The trivial (one-sheeted) cover is the `1`-fold disconnected cover along a circle.
Catalogue: qt-con-coproduct-pull-back-of-the-n-fold-disconnected-cover. -/
theorem connected_one_isDisconnected (X : TangleSkeleton) (x : Fin X.circles) :
    (SkeletonCover.connected X x 1 one_pos).IsDisconnected (.inl x) 1 := by
  refine ⟨fun j => ?_, fun j => ?_⟩ <;> simp [SkeletonCover.connected, Finset.filter_eq']

/-- The connected double cover of a circle is not a disconnected cover, though it has one
component over each: catches a disconnected cover that counts components only.
Catalogue: qt-con-coproduct-pull-back-of-the-n-fold-disconnected-cover. -/
theorem connected_two_not_isDisconnected (X : TangleSkeleton) (x : Fin X.circles) :
    ¬ (SkeletonCover.connected X x 2 two_pos).IsDisconnected (.inl x) 1 := fun h => by
  have := h.1 (.inl x)
  simp [SkeletonCover.connected] at this

/-- `D ↦ D` as a Chinese character diagram: catches the zero map or a reindexing.
Catalogue: qt-con-the-map-c-a-c-a-t. -/
theorem ofChords_single {n : ℕ} (D : ((TangleSkeleton.twist 0).withCircles 1).ChordGenerator n) :
    ClosedJacobiSpace.ofChords R n (.single D 1) = ClosedJacobiSpace.mk R ⟨D.1, fun e he =>
      ⟨e, by obtain ⟨j, t, rfl⟩ := D.2.1 e he; rfl, .refl⟩⟩ := by
  simp [ClosedJacobiSpace.ofChords, ClosedJacobiSpace.mk]

/-- `φ_c` sends the class of a chord diagram to its class as a Chinese character diagram.
Catalogue: qt-con-the-map-c-a-c-a-t. -/
theorem ofChordModule_mk {n : ℕ} (D : ((TangleSkeleton.twist 0).withCircles 1).ChordGenerator n)
    (h : TangleSkeleton.chordRelations R _ n ≤ LinearMap.ker (ClosedJacobiSpace.ofChords R n)) :
    ClosedJacobiSpace.ofChordModule R n h (Submodule.Quotient.mk (.single D 1)) =
      ClosedJacobiSpace.mk R ⟨D.1, fun e he =>
        ⟨e, by obtain ⟨j, t, rfl⟩ := D.2.1 e he; rfl, .refl⟩⟩ := by
  simp [ClosedJacobiSpace.ofChordModule, ClosedJacobiSpace.ofChords, ClosedJacobiSpace.mk]

/-- `φ_c` sends renamed chord diagrams to the same class: the renaming half of the chord relations
lies in its kernel. Catches a map not descending to `A^c_n`.
Catalogue: qt-con-the-map-c-a-c-a-t. -/
theorem ofChords_iso {n : ℕ} (D D' : ((TangleSkeleton.twist 0).withCircles 1).ChordGenerator n)
    (h : D.1.IsIso D'.1) : ClosedJacobiSpace.ofChords R n (.single D 1 - .single D' 1) = 0 := by
  rw [map_sub, ofChords_single, ofChords_single, sub_eq_zero, ClosedJacobiSpace.mk,
    ClosedJacobiSpace.mk, Submodule.Quotient.eq]
  refine Submodule.subset_span ?_
  rw [Set.mem_ofPred_eq, Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  exact Relator.iso h

/-- The empty chord diagram, of degree `0`, on the circle. -/
def emptyCD : ((TangleSkeleton.twist 0).withCircles 1).ChordGenerator 0 :=
  ⟨emptyD, fun e he => absurd he (Finset.notMem_empty e), by simp [JacobiDiagram.degree, emptyD]⟩

/-- The case `n = 0`: `φ_c` sends the empty chord diagram to the class of the empty closed
diagram. Catches a map that is `0` in degree `0`.
Catalogue: qt-con-the-map-c-a-c-a-t. -/
theorem ofChords_emptyCD :
    ClosedJacobiSpace.ofChords R 0 (.single emptyCD 1) =
      ClosedJacobiSpace.mk R ⟨emptyD, fun e he => absurd he (Finset.notMem_empty e)⟩ :=
  ofChords_single R emptyCD

/-- A relator without AS and IHX is a relator. -/
theorem relator_true {X : TangleSkeleton} {Y : Type*} {r : JacobiDiagram X Y →₀ R}
    (hr : Relator R false r) : Relator R true r := by
  cases hr with
  | iso h => exact .iso h
  | as h _ => exact absurd h (by decide)
  | ihx h _ => exact absurd h (by decide)
  | stu h => exact .stu h

/-- The one-chord diagram on the circle, of degree `1`. -/
def oneChordCD : ((TangleSkeleton.twist 0).withCircles 1).ChordGenerator 1 :=
  ⟨footChord (.inl c0) 0 1 zero_ne_one, fun e he => by
    simp only [footChord, edge, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> exact ⟨_, _, rfl⟩, by decide⟩

/-- `φ_c` does not kill the one-chord diagram on the circle: the weight system `noVertex` kills
every STU relator and is `1` on it.
Catalogue: qt-con-the-map-c-a-c-a-t. -/
theorem ofChords_oneChord_ne_zero [Nontrivial R] :
    ClosedJacobiSpace.ofChords R 1 (.single oneChordCD 1) ≠ 0 := by
  rw [ofChords_single, ClosedJacobiSpace.mk]
  intro h
  have hle : Submodule.span R {r : NamedChineseCharacterDiagram →₀ R |
      Relator R false (r.mapDomain Subtype.val)} ≤
      LinearMap.ker (noVertex R _ Empty ∘ₗ Finsupp.lmapDomain R R Subtype.val) :=
    Submodule.span_le.2 fun r hr => LinearMap.mem_ker.2 (by
      rw [LinearMap.comp_apply, Finsupp.lmapDomain_apply]
      exact noVertex_relator R (relator_true R hr))
  have := hle ((Submodule.Quotient.mk_eq_zero _).1 h)
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, noVertex_single, if_neg] at this
  · exact one_ne_zero this
  · rintro ⟨v, hv⟩
    simp [oneChordCD, footChord, edge] at hv

/-- The degree of a chord diagram is half its number of half-edges. -/
theorem degree_of_isChordDiagram {X : TangleSkeleton} {Y : Type*} {D : JacobiDiagram X Y}
    (h : D.IsChordDiagram) : D.degree = D.ends.card / 2 := by
  have h1 : D.ends.filter (·.isInner) = ∅ := Finset.filter_eq_empty_iff.2 fun e he => by
    obtain ⟨j, t, rfl⟩ := h e he; simp [HalfEdge.isInner]
  have h2 : D.ends.filter (!·.isInner) = D.ends := Finset.filter_true_of_mem fun e he => by
    obtain ⟨j, t, rfl⟩ := h e he; simp [HalfEdge.isInner]
  rw [JacobiDiagram.degree, h1, h2, Finset.card_empty, Nat.zero_div, zero_add]

/-- An STU triple whose `T` is a chord diagram of degree `1` has `U = T` (its vertex has a
loop: otherwise `T` has four feet). -/
theorem eq_of_isSTU_of_degree_eq_one {X : TangleSkeleton} {Y : Type*}
    {S T U : JacobiDiagram X Y} (h : IsSTU S T U) (hT : T.IsChordDiagram) (hd : T.degree = 1) :
    T = U := by
  obtain ⟨v, j, t, t', htt, hS0, hgap, hrel, hT'⟩ := h
  have hft : (HalfEdge.foot j t : HalfEdge X Y) ≠ .foot j t' := fun e =>
    (ne_of_lt htt) (HalfEdge.foot.inj e).2
  by_cases hl : S.pair (.inner v 1) = .inner v 2
  · have h1 : T.pair (.foot j t) = .foot j t' := by rw [hT', if_pos rfl, if_pos hl]
    have h2 : T.pair (.foot j t') = .foot j t := by
      rw [hT', if_neg hft.symm, if_pos rfl, if_pos hl]
    have hp : ∀ e, U.pair e = T.pair e := fun e => by
      have := hrel (Equiv.swap (.foot j t) (.foot j t') e)
      rw [Equiv.swap_apply_self] at this
      rw [this]
      by_cases he : e = .foot j t
      · subst he; rw [Equiv.swap_apply_left, h2, Equiv.swap_apply_left, h1]
      by_cases he' : e = .foot j t'
      · subst he'; rw [Equiv.swap_apply_right, h1, Equiv.swap_apply_right, h2]
      rw [Equiv.swap_apply_of_ne_of_ne he he']
      refine Equiv.swap_apply_of_ne_of_ne (fun hq => he' ?_) fun hq => he ?_
      · rw [← T.pair_pair e, hq, h1]
      · rw [← T.pair_pair e, hq, h2]
    refine JacobiDiagram.ext (Finset.ext fun e => ?_) (funext fun e => (hp e).symm)
    rw [← not_iff_not, ← T.pair_eq_self, ← U.pair_eq_self, hp]
  · exfalso
    have hT1 : T.pair (.foot j t) = S.pair (.inner v 2) := by rw [hT', if_pos rfl, if_neg hl]
    have hT2 : T.pair (.foot j t') = S.pair (.inner v 1) := by
      rw [hT', if_neg hft.symm, if_pos rfl, if_neg hl]
    have hv0 : HalfEdge.inner v 0 ∈ S.ends := mem_of_pair_ne S (by rw [hS0]; simp)
    have hSt : S.pair (.foot j t) = .inner v 0 := by rw [← hS0, S.pair_pair]
    have ht' : HalfEdge.foot j t' ∉ S.ends := hgap t' htt le_rfl
    have ha := pair_mem S (S.inner_mem v 0 2 hv0)
    have hb := pair_mem S (S.inner_mem v 0 1 hv0)
    have hat : S.pair (.inner v 2) ≠ .foot j t := fun e => by
      have := congrArg S.pair e; rw [S.pair_pair, hSt] at this; simp at this
    have hbt : S.pair (.inner v 1) ≠ .foot j t := fun e => by
      have := congrArg S.pair e; rw [S.pair_pair, hSt] at this; simp at this
    have hab : S.pair (.inner v 2) ≠ S.pair (.inner v 1) := fun e => by
      have := congrArg S.pair e; rw [S.pair_pair, S.pair_pair] at this; simp at this
    have hat' : S.pair (.inner v 2) ≠ .foot j t' := fun e => ht' (e ▸ ha)
    have hbt' : S.pair (.inner v 1) ≠ .foot j t' := fun e => ht' (e ▸ hb)
    have hsub : ({.foot j t, .foot j t', S.pair (.inner v 2), S.pair (.inner v 1)} :
        Finset (HalfEdge X Y)) ⊆ T.ends := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact mem_of_pair_ne T (by rw [hT1]; exact hat)
      · exact mem_of_pair_ne T (by rw [hT2]; exact hbt')
      · rw [← hT1]; exact pair_mem T (mem_of_pair_ne T (by rw [hT1]; exact hat))
      · rw [← hT2]; exact pair_mem T (mem_of_pair_ne T (by rw [hT2]; exact hbt'))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hft, hat.symm, hbt.symm]),
      Finset.card_insert_of_notMem (by simp [hat'.symm, hbt'.symm]), Finset.card_pair hab] at hcard
    rw [degree_of_isChordDiagram hT] at hd
    omega

/-- The descent hypothesis of `φ_c` holds in degree `1`: the renaming relations go to `0`
(`ofChords_iso`), and a 4T relation of degree `1` is `0` (each of its STU pairs is a loop).
Catches a hypothesis no map satisfies (a vacuous `φ_c`).
Catalogue: qt-con-the-map-c-a-c-a-t. -/
theorem ofChordModule_hyp_one :
    TangleSkeleton.chordRelations R _ 1 ≤ LinearMap.ker (ClosedJacobiSpace.ofChords R 1) := by
  refine Submodule.span_le.2 ?_
  rintro x (⟨D, D', h, rfl⟩ | ⟨D, h4, rfl⟩)
  · exact LinearMap.mem_ker.2 (ofChords_iso R D D' h)
  · obtain ⟨-, -, -, -, S, S', -, h1, h2⟩ := h4
    have e1 : D 0 = D 1 := Subtype.ext (eq_of_isSTU_of_degree_eq_one h1 (D 0).2.1 (D 0).2.2)
    have e2 : D 2 = D 3 := Subtype.ext (eq_of_isSTU_of_degree_eq_one h2 (D 2).2.1 (D 2).2.2)
    rw [SetLike.mem_coe, LinearMap.mem_ker, e1, e2, sub_self, zero_sub, neg_add_cancel, map_zero]

/-- `φ_c : A^c_1 → A^t` (with `ofChordModule_hyp_one`) does not kill the class of the one-chord
diagram: catches the zero map and a `φ_c` landing where the chord is killed.
Catalogue: qt-con-the-map-c-a-c-a-t. -/
theorem ofChordModule_oneChord_ne_zero [Nontrivial R] :
    ClosedJacobiSpace.ofChordModule R 1 (ofChordModule_hyp_one R)
      (Submodule.Quotient.mk (.single oneChordCD 1)) ≠ 0 := by
  rw [ClosedJacobiSpace.ofChordModule, Submodule.liftQ_apply]
  exact ofChords_oneChord_ne_zero R

/-- `u₀₁`, the chord joining the strands `0` and `1` at the height `0`. -/
def u01 : JacobiDiagram (.linesCircles 2 0) Empty :=
  edge (.foot (.inr ⟨0, by decide⟩) 0) (.foot (.inr ⟨1, by decide⟩) 0) (by simp) rfl rfl

/-- `u₀₁` is a horizontal chord diagram of degree `1`.
Catalogue: qt-def-horizontal-chord-diagram. -/
theorem isHorizontal_u01 : u01.IsHorizontal ∧ u01.degree = 1 := by
  refine ⟨⟨fun e he => ?_, fun j t h => ?_⟩, by decide⟩
  · simp only [u01, edge, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> exact ⟨_, _, rfl⟩
  · simp only [u01, edge, Finset.mem_insert, Finset.mem_singleton, HalfEdge.foot.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨.inr ⟨1, by decide⟩, by decide, by simp [u01, edge]⟩
    · exact ⟨.inr ⟨0, by decide⟩, by decide, by simp [u01, edge]⟩

/-- A chord joining two strands at two heights is not horizontal: catches chords allowed to slant.
Catalogue: qt-def-horizontal-chord-diagram. -/
theorem not_isHorizontal_slanted :
    ¬ (edge (X := .linesCircles 2 0) (Y := Empty) (.foot (.inr ⟨0, by decide⟩) 0)
      (.foot (.inr ⟨1, by decide⟩) 1) (by simp) rfl rfl).IsHorizontal := by
  rintro ⟨-, h⟩
  obtain ⟨j', -, hj'⟩ := h (.inr ⟨0, by decide⟩) 0 (by simp [edge])
  simp [edge] at hj'

/-- A chord joining two points of one strand is not horizontal: catches chords along a strand.
Catalogue: qt-def-horizontal-chord-diagram. -/
theorem not_isHorizontal_sameStrand :
    ¬ (footChord (X := .linesCircles 1 0) (Y := Empty) a0 0 1 zero_ne_one).IsHorizontal := by
  rintro ⟨-, h⟩
  obtain ⟨j', -, hj'⟩ := h a0 0 (by simp [footChord, edge])
  simp [footChord, edge] at hj'

/-- On two strands no strand is its own other strand. -/
theorem rev_ne (i : Fin (TangleSkeleton.linesCircles 2 0).arcs) : i.rev ≠ i := by
  fin_cases i <;> decide

/-- On two strands the other strand of `i` is `i.rev`. -/
theorem eq_rev_of_ne {i j : Fin (TangleSkeleton.linesCircles 2 0).arcs} (h : j ≠ i) :
    j = i.rev := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd rfl h

/-- The horizontal chords joining the two strands at the heights `S`. -/
def chords2 (S : Finset ℕ) : JacobiDiagram (.linesCircles 2 0) Empty where
  ends := (Finset.univ ×ˢ S).image fun p : Fin 2 × ℕ => .foot (.inr p.1) p.2
  pair
    | .foot (.inr i) t => if t ∈ S then .foot (.inr i.rev) t else .foot (.inr i) t
    | e => e
  pair_pair := by
    rintro (_ | _ | ⟨c | i, t⟩)
    · rfl
    · rfl
    · rfl
    · by_cases ht : t ∈ S <;> simp [ht]
  pair_eq_self := by
    rintro (_ | _ | ⟨c | i, t⟩)
    · simp
    · simp
    · exact c.elim0
    · by_cases ht : t ∈ S
      · dsimp only
        rw [if_pos ht]
        refine iff_of_false (fun h => rev_ne i (Sum.inr_injective (HalfEdge.foot.inj h).1))
          (not_not.2 (Finset.mem_image.2
            ⟨(i, t), Finset.mem_product.2 ⟨Finset.mem_univ _, ht⟩, rfl⟩))
      · simp [ht]
  inner_mem v k k' h := by simp at h

/-- The feet of `chords2 S`. -/
theorem mem_chords2 {S : Finset ℕ} {e : HalfEdge (.linesCircles 2 0) Empty} :
    e ∈ (chords2 S).ends ↔ ∃ i t, t ∈ S ∧ e = .foot (.inr i) t := by
  simp only [chords2, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
    Prod.exists]
  exact ⟨fun ⟨i, t, ht, he⟩ => ⟨i, t, ht, he.symm⟩, fun ⟨i, t, ht, he⟩ => ⟨i, t, ht, he.symm⟩⟩

/-- `chords2 S` is horizontal. -/
theorem isHorizontal_chords2 (S : Finset ℕ) : (chords2 S).IsHorizontal := by
  refine ⟨fun e he => ?_, fun j t h => ?_⟩
  · obtain ⟨i, t, -, rfl⟩ := mem_chords2.1 he
    exact ⟨_, _, rfl⟩
  · obtain ⟨i, t', ht, he⟩ := mem_chords2.1 h
    simp only [HalfEdge.foot.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨.inr i.rev, fun h => ?_, by simp [chords2, ht]⟩
    exact rev_ne i (Sum.inr_injective h)

/-! ### `y`-edges: edges one of whose ends is a leg labelled `y` -/

section YEdges

variable {X : TangleSkeleton} {Y : Type*}

/-- The source's wording: an edge of the diagram is a `y`-edge exactly when one of its two ends
is a leg labelled `y`. -/
theorem mem_yEdges_iff_end (D : JacobiDiagram X Y) (y : Y) {e : HalfEdge X Y} (he : e ∈ D.ends) :
    s(e, D.pair e) ∈ yEdges D y ↔ (∃ n, e = .leg y n) ∨ ∃ n, D.pair e = .leg y n := by
  have hpe : D.pair e ∈ D.ends := by
    by_contra h
    have h1 := (D.pair_eq_self (D.pair e)).2 h
    rw [D.pair_pair] at h1
    exact ((D.pair_eq_self e).1 h1.symm) he
  simp only [yEdges, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e', ⟨-, n, rfl⟩, h⟩
    rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl ⟨n, h1.symm⟩
    · exact Or.inr ⟨n, h1.symm⟩
  · rintro (⟨n, rfl⟩ | ⟨n, hn⟩)
    · exact ⟨_, ⟨he, n, rfl⟩, rfl⟩
    · exact ⟨D.pair e, ⟨hpe, n, hn⟩, by rw [D.pair_pair, Sym2.eq_swap]⟩

/-- Every `y`-edge is an edge of the diagram: an unordered pair of two distinct ends that are
paired with each other. -/
theorem exists_of_mem_yEdges (D : JacobiDiagram X Y) (y : Y) {z : Sym2 (HalfEdge X Y)}
    (hz : z ∈ yEdges D y) : ∃ e ∈ D.ends, z = s(e, D.pair e) ∧ D.pair e ≠ e := by
  simp only [yEdges, Finset.mem_image, Finset.mem_filter] at hz
  obtain ⟨e, ⟨he, -⟩, rfl⟩ := hz
  exact ⟨e, he, rfl, fun h => ((D.pair_eq_self e).1 h) he⟩

/-- There are at most as many `y`-edges as legs labelled `y`. -/
theorem card_yEdges_le (D : JacobiDiagram X Y) (y : Y) :
    (yEdges D y).card ≤ (D.ends.filter fun e => ∃ n, e = .leg y n).card :=
  Finset.card_image_le

/-- The tripod has three `y`-edges, one from each leg to the trivalent vertex. -/
theorem yEdges_tripod :
    yEdges tripod () = {s(.leg () 0, .inner 0 0), s(.leg () 1, .inner 0 1),
      s(.leg () 2, .inner 0 2)} ∧ (yEdges tripod ()).card = 3 := by
  have h : yEdges tripod () = {s(.leg () 0, .inner 0 0), s(.leg () 1, .inner 0 1),
      s(.leg () 2, .inner 0 2)} := by
    ext z
    simp only [yEdges, tripod, Finset.mem_image, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨e, ⟨he, n, hn⟩, rfl⟩
      subst hn
      simp only [reduceCtorEq, HalfEdge.leg.injEq, true_and, false_or] at he
      rcases he with rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨.leg () 0, ⟨by simp, 0, rfl⟩, by simp⟩
      · exact ⟨.leg () 1, ⟨by simp, 1, rfl⟩, by simp⟩
      · exact ⟨.leg () 2, ⟨by simp, 2, rfl⟩, by simp⟩
  refine ⟨h, ?_⟩
  rw [h, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp
  · simp

/-- The theta graph has no legs, so it has no `y`-edge although it has three edges. -/
theorem yEdges_theta (y : Y) : yEdges (theta (Y := Y)) y = ∅ := by
  simp only [yEdges, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
  intro e he
  simp only [theta, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The label matters: a strut between two legs labelled `true` is a `true`-edge and not a
`false`-edge. -/
theorem yEdges_strut_bool :
    yEdges (strut (X := X) true) true = {s(.leg true 0, .leg true 1)} ∧
      yEdges (strut (X := X) true) false = ∅ := by
  constructor
  · ext z
    simp only [yEdges, strut, edge, Finset.mem_image, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨e, ⟨he, -⟩, rfl⟩
      rcases he with rfl | rfl <;> simp [Sym2.eq_swap]
    · rintro rfl
      exact ⟨_, ⟨Or.inl rfl, 0, rfl⟩, by simp⟩
  · simp only [yEdges, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
    intro e he
    simp only [strut, edge, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp

/-- An edge from a leg labelled `true` to a leg labelled `false` is the one `true`-edge and the
one `false`-edge of its diagram. -/
theorem yEdges_mixed_strut :
    yEdges (edge (X := X) (.leg true 0) (.leg false 0) (by simp) rfl rfl) true =
        {s(.leg true 0, .leg false 0)} ∧
      yEdges (edge (X := X) (.leg true 0) (.leg false 0) (by simp) rfl rfl) false =
        {s(.leg true 0, .leg false 0)} := by
  constructor <;>
  · ext z
    simp only [yEdges, edge, Finset.mem_image, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨e, ⟨he, -⟩, rfl⟩
      rcases he with rfl | rfl <;> simp [Sym2.eq_swap]
    · rintro rfl
      first
        | exact ⟨.leg true 0, ⟨Or.inl rfl, 0, rfl⟩, by simp⟩
        | exact ⟨.leg false 0, ⟨Or.inr rfl, 0, rfl⟩, by simp [Sym2.eq_swap]⟩

/-- A leg attached to the skeleton: the edge from a leg labelled `()` to a point of the
component `j` is a `y`-edge, its other end being a foot. -/
theorem yEdges_leg_foot (j : Fin X.circles ⊕ Fin X.arcs) :
    yEdges (edge (Y := Unit) (.leg () 0) (.foot j 0) (by simp) rfl rfl) () =
      {s(.leg () 0, .foot j 0)} := by
  ext z
  simp only [yEdges, edge, Finset.mem_image, Finset.mem_filter, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨e, ⟨he, n, hn⟩, rfl⟩
    rcases he with rfl | rfl
    · simp
    · simp at hn
  · rintro rfl
    exact ⟨_, ⟨Or.inl rfl, 0, rfl⟩, by simp⟩

end YEdges

end JacobiDiagram.PairingSanity
