import Canon.Lemmas.JacobiDiagram.TwoChords
import Canon.Topology.Knot.Kontsevich.Basic
import Canon.Topology.Knot.Kontsevich.FramedTangle

noncomputable section

open scoped Manifold

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝒪" l => (LinkPattern.ofCircles l : LinkPattern 𝓘(ℝ, ℝ³) ℝ³)

namespace KontsevichBasicSanity

open JacobiDiagram (HalfEdge)

variable {X : TangleSkeleton} {Y : Type*} [DecidableEq Y]

/-- The diagram with the single edge `{a, b}` between univalent half-edges `a ≠ b`. -/
def edgeDiagram (a b : HalfEdge X Y) (hab : a ≠ b) (ha : a.isInner = false)
    (hb : b.isInner = false) : JacobiDiagram X Y where
  ends := {a, b}
  pair := Equiv.swap a b
  pair_pair e := Equiv.swap_apply_self a b e
  pair_eq_self e := by
    by_cases ha' : e = a
    · subst ha'; simp [hab, hab.symm]
    · by_cases hb' : e = b
      · subst hb'; simp [hab, hab.symm]
      · simp [Equiv.swap_apply_of_ne_of_ne ha' hb', ha', hb']
  inner_mem v k k' h := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · rw [← h] at ha; simp [HalfEdge.isInner] at ha
    · rw [← h] at hb; simp [HalfEdge.isInner] at hb

/-- A single edge is connected (helper for the membership propositions below). -/
theorem edgeDiagram_isConnected (a b : HalfEdge X Y) (hab : a ≠ b) (ha : a.isInner = false)
    (hb : b.isInner = false) : (edgeDiagram a b hab ha hb).IsConnected := by
  refine ⟨⟨a, by simp [edgeDiagram]⟩, fun e he e' he' => ?_⟩
  simp only [edgeDiagram, Finset.mem_insert, Finset.mem_singleton] at he he'
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact .refl
  · exact .single (Or.inl (by simp [edgeDiagram]))
  · exact .single (Or.inl (by simp [edgeDiagram]))
  · exact .refl

/-- The strut in `B`: one edge between two legs. -/
def strut : JacobiDiagram (.twist 0) Unit :=
  edgeDiagram (.leg () 0) (.leg () 1) (by simp) rfl rfl

/-- A strut whose legs carry the marks `i` and `j`. -/
def markedStrut {m : ℕ} (i j : Fin m) : JacobiDiagram (.twist 0) (Fin m) :=
  edgeDiagram (.leg i 0) (.leg j 1) (by simp) rfl rfl

/-- The one-chord diagram on the circle. -/
def chord : JacobiDiagram ((TangleSkeleton.twist 0).withCircles 1) Empty :=
  edgeDiagram (.foot (.inl ⟨0, Nat.one_pos⟩) 0) (.foot (.inl ⟨0, Nat.one_pos⟩) 1) (by simp) rfl rfl

/-- The vacuum theta graph: slot `k` of vertex `0` joined to slot `k` of vertex `1`. -/
def theta : JacobiDiagram (.twist 0) Empty where
  ends := {.inner 0 0, .inner 0 1, .inner 0 2, .inner 1 0, .inner 1 1, .inner 1 2}
  pair := fun | .inner 0 k => .inner 1 k | .inner 1 k => .inner 0 k | e => e
  pair_pair e := by rcases e with ⟨_ | _ | v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩ <;> rfl
  pair_eq_self e := by
    rcases e with ⟨_ | _ | v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
    · fin_cases k <;> simp
    · fin_cases k <;> simp
    · simp
    · exact y.elim
    · exact j.elim (fun i => i.elim0) (fun i => i.elim0)
  inner_mem v k k' h := by
    simp only [Finset.mem_insert, Finset.mem_singleton, JacobiDiagram.HalfEdge.inner.injEq] at h ⊢
    fin_cases k' <;> omega

omit [DecidableEq Y] in
/-- The empty graph is not connected, so `1 ∉` the spanning set of `A(S¹)_conn`. Catches an
`empty` that is not the empty graph. Catalogue:
qt-def-a-s-1-conn-the-connected-jacobi-diagrams-on-s-1. -/
theorem not_isConnected_empty : ¬ (JacobiDiagram.empty X Y).IsConnected :=
  fun h => Finset.not_nonempty_empty h.1

/-- The one-chord diagram on `S¹` is connected. -/
theorem chord_isConnected : chord.IsConnected := edgeDiagram_isConnected _ _ _ _ _

/-- The class of the one-chord diagram lies in `A(S¹)_conn`. Catches a span over the wrong
diagrams (the disconnected ones). Catalogue:
qt-def-a-s-1-conn-the-connected-jacobi-diagrams-on-s-1. -/
theorem chord_mem_connectedPart : (Submodule.Quotient.mk (.single chord 1) :
    JacobiSpace ℚ ((TangleSkeleton.twist 0).withCircles 1) Empty) ∈
      JacobiSpace.connectedPart ℚ _ _ :=
  Submodule.subset_span ⟨chord, chord_isConnected, rfl⟩

/-- The strut (a tree) has loop degree `-1`. Catches a sum instead of a difference of vertex
counts, or a natural-number loop degree. Catalogue:
qt-def-loop-degree-grading-on-connected-jacobi-diagrams. -/
theorem loopDegree_strut : strut.loopDegree = -1 := by decide

/-- The theta graph (two trivalent vertices, no legs, `b₁ = 2`) has loop degree `1`. Catches a loop
degree counting half-edges rather than vertices. Catalogue:
qt-def-loop-degree-grading-on-connected-jacobi-diagrams. -/
theorem loopDegree_theta : theta.loopDegree = 1 := by decide

/-- The class of the strut lies in `Bconn^(loop -1)`. Catches a closure that forgets the generators and a wrong loop degree. Catalogue:
qt-def-loop-degree-grading-on-connected-jacobi-diagrams. -/
theorem strut_mem_loopPart : JacobiAlgebra.toCompletion ℚ Unit (RingQuot.mkAlgHom ℚ
    (JacobiDiagram.AlgRel ℚ Unit) (FreeAlgebra.ι ℚ strut)) ∈ OpenJacobiAlgebra.loopPart ℚ (-1) := by
  rw [OpenJacobiAlgebra.loopPart, JacobiAlgebra.completedSpan, Submodule.mem_iInf]
  intro n
  rw [Submodule.mem_comap]
  exact Submodule.mem_map_of_mem
    (Submodule.subset_span ⟨strut, ⟨edgeDiagram_isConnected _ _ _ _ _, loopDegree_strut⟩, rfl⟩)

/-- Each loop-degree part lies in `Bconn`. Catches a `loopPart` without connectedness and a
`connectedPart` over boundary-connected diagrams. Catalogue:
qt-def-loop-degree-grading-on-connected-jacobi-diagrams. -/
theorem loopPart_le_connectedPart (l : ℤ) :
    OpenJacobiAlgebra.loopPart ℚ l ≤ OpenJacobiAlgebra.connectedPart ℚ :=
  iInf_mono fun _ => Submodule.comap_mono (Submodule.map_mono
    (Submodule.span_mono (Set.image_mono fun _ hD => hD.1)))

/-- A strut with both legs on the mark `0` is not fully marked. Catches a definition that allows
more than one leg on the same mark.
Catalogue: qt-con-the-space-m-of-fully-marked-1-1-graded-chinese-characters. -/
theorem not_isFullyMarked_markedStrut : ¬ (markedStrut (0 : Fin 1) 0).IsFullyMarked :=
  fun h => absurd (h.2 0) (by decide)

/-- The strut on the marks `0, 1` lies in `Γ₂`. Catches a `legLabel` that loses the marks
and a span over the wrong diagrams. Catalogue:
qt-con-the-space-m-of-fully-marked-1-1-graded-chinese-characters. -/
theorem markedStrut_mem_fullyMarkedPart : (Submodule.Quotient.mk (.single (markedStrut 0 1) 1) :
    JacobiSpace ℚ (.twist 0) (Fin 2)) ∈ JacobiSpace.fullyMarkedPart ℚ 2 := by
  refine Submodule.subset_span ⟨markedStrut 0 1, ⟨fun e he => ⟨e, ?_, .refl⟩, fun i => ?_⟩, rfl⟩
  · simp only [markedStrut, edgeDiagram, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> rfl
  · revert i; decide

/-- The empty diagram is fully marked exactly when there are no marks: `[∅] ∈ Γ₀`, while for
`m + 1` marks the empty diagram carries no leg with mark `0`. Degenerate case. Catches a fully
marked condition that drops the one-leg-per-mark count, or that holds for no diagram at all.
Catalogue: qt-con-the-space-m-of-fully-marked-1-1-graded-chinese-characters. -/
theorem isFullyMarked_empty_iff (m : ℕ) :
    (JacobiDiagram.empty (.twist 0) (Fin m)).IsFullyMarked ↔ m = 0 := by
  constructor
  · rintro ⟨-, h⟩
    cases m with
    | zero => rfl
    | succ k => exact absurd (h 0) (by simp [JacobiDiagram.empty])
  · rintro rfl
    exact ⟨fun e he => absurd he (Finset.notMem_empty e), fun i => i.elim0⟩

omit [DecidableEq Y] in
/-- `D.relabel σ` is `D` renamed by `HalfEdge.mapLeg σ` (API lemma). -/
theorem isRelabel_relabel (σ : Equiv.Perm Y) (D : JacobiDiagram X Y) :
    JacobiDiagram.IsRelabel (HalfEdge.mapLeg σ) D (D.relabel σ) := fun e => by
  simp only [JacobiDiagram.relabel, Equiv.symm_apply_apply]

omit [DecidableEq Y] in
/-- The half-edges of `D.relabel σ` (API lemma). -/
theorem mem_relabel_ends {σ : Equiv.Perm Y} {D : JacobiDiagram X Y} {e : HalfEdge X Y} :
    e ∈ (D.relabel σ).ends ↔ (HalfEdge.mapLeg σ).symm e ∈ D.ends :=
  Finset.mem_map_equiv

omit [DecidableEq Y] in
/-- A renaming of `D` by `HalfEdge.mapLeg σ` is `D.relabel σ` (API lemma). -/
theorem eq_relabel_of_isRelabel {σ : Equiv.Perm Y} {D E : JacobiDiagram X Y}
    (h : JacobiDiagram.IsRelabel (HalfEdge.mapLeg σ) D E) : E = D.relabel σ := by
  have hp : E.pair = (D.relabel σ).pair := funext fun e => by
    have := h ((HalfEdge.mapLeg σ).symm e)
    rwa [Equiv.apply_symm_apply] at this
  exact JacobiDiagram.ext (Finset.ext fun e => by
    rw [← not_iff_not, ← E.pair_eq_self, ← (D.relabel σ).pair_eq_self, hp]) hp

/-- The value of `JacobiSpace.relabel` on the class of a diagram (API lemma). -/
theorem relabel_mk {R : Type*} [CommRing R] {m : ℕ} (π : Equiv.Perm (Fin m))
    (D : JacobiDiagram (.twist 0) (Fin m)) (r : R) :
    JacobiSpace.relabel R m π (Submodule.Quotient.mk (.single D r)) =
      Submodule.Quotient.mk (.single (D.relabel π) r) := by
  rw [JacobiSpace.relabel, Submodule.mapQ_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]

omit [DecidableEq Y] in
/-- Renaming the marks by `1` is the identity. -/
theorem mapLeg_one : HalfEdge.mapLeg (X := X) (1 : Equiv.Perm Y) = 1 :=
  Equiv.ext fun e => by cases e <;> rfl

omit [DecidableEq Y] in
/-- Renaming the marks is multiplicative. -/
theorem mapLeg_mul (π ρ : Equiv.Perm Y) :
    HalfEdge.mapLeg (X := X) (π * ρ) = HalfEdge.mapLeg π * HalfEdge.mapLeg ρ :=
  Equiv.ext fun e => by cases e <;> rfl

omit [DecidableEq Y] in
/-- Renamings compose. -/
theorem isRelabel_trans {a b : Equiv.Perm (HalfEdge X Y)} {D E F : JacobiDiagram X Y}
    (h : JacobiDiagram.IsRelabel a D E) (h' : JacobiDiagram.IsRelabel b E F) :
    JacobiDiagram.IsRelabel (b * a) D F := fun e => by
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h', h]

omit [DecidableEq Y] in
/-- `D.relabel 1 = D`. -/
theorem relabel_one (D : JacobiDiagram X Y) : D.relabel 1 = D :=
  (eq_relabel_of_isRelabel fun e => by rw [mapLeg_one]; rfl).symm

omit [DecidableEq Y] in
/-- `D.relabel (π ρ) = (D.relabel ρ).relabel π`. -/
theorem relabel_mul (π ρ : Equiv.Perm Y) (D : JacobiDiagram X Y) :
    D.relabel (π * ρ) = (D.relabel ρ).relabel π :=
  (eq_relabel_of_isRelabel (by
    rw [mapLeg_mul]
    exact isRelabel_trans (isRelabel_relabel ρ D) (isRelabel_relabel π (D.relabel ρ)))).symm

section Action

variable (R : Type*) [CommRing R] (m : ℕ)

/-- Renaming the marks by `1` on `A(∅ ∪ Fin m)` is the identity. -/
theorem relabelSpace_one : JacobiSpace.relabel R m 1 = LinearMap.id :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext fun D r => by
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, relabel_mk, relabel_one,
      LinearMap.id_apply])

/-- Renaming the marks on `A(∅ ∪ Fin m)` is multiplicative. -/
theorem relabelSpace_mul (π ρ : Equiv.Perm (Fin m)) :
    JacobiSpace.relabel R m (π * ρ) = JacobiSpace.relabel R m π ∘ₗ JacobiSpace.relabel R m ρ :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext fun D r => by
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, relabel_mk, relabel_mul])

/-- `x · 1 = x`. -/
theorem fullyMarkedAction_one : JacobiSpace.fullyMarkedAction R m 1 = LinearMap.id :=
  LinearMap.ext fun x => Subtype.ext (by
    simp only [JacobiSpace.fullyMarkedAction, LinearMap.restrict_apply, inv_one,
      relabelSpace_one, LinearMap.id_apply])

/-- The defined action is a right action: `x · (σ τ) = (x · σ) · τ`. Catches a left action, or
renaming by `σ` instead of `σ⁻¹`. Catalogue:
qt-con-the-space-m-of-fully-marked-1-1-graded-chinese-characters. -/
theorem fullyMarkedAction_mul (σ τ : Equiv.Perm (Fin m)) :
    JacobiSpace.fullyMarkedAction R m (σ * τ) =
      JacobiSpace.fullyMarkedAction R m τ ∘ₗ JacobiSpace.fullyMarkedAction R m σ :=
  LinearMap.ext fun x => Subtype.ext (by
    simp only [JacobiSpace.fullyMarkedAction, LinearMap.restrict_apply, mul_inv_rev,
      relabelSpace_mul, LinearMap.comp_apply])

/-- The value of the defined action on a diagram class: `[D] · σ = [E]` for `E` the diagram `D`
with the mark `j` renamed `σ⁻¹ j` (the `smul_mk` law). Catches renaming by `σ` instead of `σ⁻¹`. Catalogue: qt-con-the-space-m-of-fully-marked-1-1-graded-chinese-characters. -/
theorem fullyMarkedAction_mk (σ : Equiv.Perm (Fin m)) (D E : JacobiDiagram (.twist 0) (Fin m))
    (hD : D.IsFullyMarked) (h : JacobiDiagram.IsRelabel (HalfEdge.mapLeg σ⁻¹) D E) :
    (JacobiSpace.fullyMarkedAction R m σ ⟨_, Submodule.subset_span ⟨D, hD, rfl⟩⟩ :
      JacobiSpace R (.twist 0) (Fin m)) = Submodule.Quotient.mk (.single E 1) := by
  rw [eq_relabel_of_isRelabel h]
  exact relabel_mk σ⁻¹ D 1

end Action

/-- The defined action on a marked strut: `[strut(i, j)] · σ = [strut(σ⁻¹ i, σ⁻¹ j)]`. Catches
renaming by `σ` instead of `σ⁻¹` in `fullyMarkedAction` or in `mapLeg`. Catalogue:
qt-con-the-space-m-of-fully-marked-1-1-graded-chinese-characters. -/
theorem fullyMarkedAction_markedStrut {m : ℕ} (σ : Equiv.Perm (Fin m)) (i j : Fin m)
    (h : (markedStrut i j).IsFullyMarked) :
    (JacobiSpace.fullyMarkedAction ℚ m σ ⟨_, Submodule.subset_span ⟨_, h, rfl⟩⟩ :
      JacobiSpace ℚ (.twist 0) (Fin m)) =
      Submodule.Quotient.mk (.single (markedStrut (σ⁻¹ i) (σ⁻¹ j)) 1) :=
  fullyMarkedAction_mk ℚ m σ _ _ h fun e => by
    change Equiv.swap (JacobiDiagram.HalfEdge.mapLeg σ⁻¹ (.leg i 0))
      (JacobiDiagram.HalfEdge.mapLeg σ⁻¹ (.leg j 1)) (JacobiDiagram.HalfEdge.mapLeg σ⁻¹ e) =
        JacobiDiagram.HalfEdge.mapLeg σ⁻¹ (Equiv.swap (.leg i 0) (.leg j 1) e)
    rw [Equiv.swap_apply_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact congrArg _ (congrArg _ (Equiv.symm_apply_apply _ _))

/-- The representation is built from the action: `op σ` acts by `fullyMarkedAction σ`. Catches a
representation not built from `fullyMarkedAction` (such as the trivial one). Catalogue:
qt-con-the-space-m-of-fully-marked-1-1-graded-chinese-characters. -/
theorem fullyMarkedRepresentation_op (R : Type*) [CommRing R] (m : ℕ)
    (σ : Equiv.Perm (Fin m)) :
    JacobiSpace.fullyMarkedRepresentation R m (.op σ) = JacobiSpace.fullyMarkedAction R m σ :=
  rfl

/-- The representation is a right action of `σ_m`: `x · (σ τ ρ) = ((x · σ) · τ) · ρ`, the order
of composition of `σ_mᵐᵒᵖ`. Catalogue:
qt-con-the-space-m-of-fully-marked-1-1-graded-chinese-characters. -/
theorem fullyMarkedRepresentation_mul_mul {m : ℕ} (σ τ ρ : Equiv.Perm (Fin m))
    (x : JacobiSpace.fullyMarkedPart ℚ m) :
    JacobiSpace.fullyMarkedRepresentation ℚ m (.op (σ * τ * ρ)) x =
      JacobiSpace.fullyMarkedRepresentation ℚ m (.op ρ)
        (JacobiSpace.fullyMarkedRepresentation ℚ m (.op τ)
          (JacobiSpace.fullyMarkedRepresentation ℚ m (.op σ) x)) := by
  rw [MulOpposite.op_mul, MulOpposite.op_mul, map_mul, map_mul]
  rfl

/-- The representation on a marked strut: `[strut(i, j)] · σ = [strut(σ⁻¹ i, σ⁻¹ j)]`. Catches a
representation not built from `fullyMarkedAction` and a renaming that does not move the
marks, in `mapLeg` or in `fullyMarkedAction`. Catalogue:
qt-con-the-space-m-of-fully-marked-1-1-graded-chinese-characters. -/
theorem fullyMarkedRepresentation_markedStrut {m : ℕ} (σ : Equiv.Perm (Fin m)) (i j : Fin m)
    (h : (markedStrut i j).IsFullyMarked) :
    (JacobiSpace.fullyMarkedRepresentation ℚ m (.op σ)
      ⟨_, Submodule.subset_span ⟨_, h, rfl⟩⟩ : JacobiSpace ℚ (.twist 0) (Fin m)) =
      Submodule.Quotient.mk (.single (markedStrut (σ⁻¹ i) (σ⁻¹ j)) 1) :=
  fullyMarkedAction_markedStrut σ i j h

/-- With no marks (`m = 0`) the representation is trivial. Degenerate case. Catalogue:
qt-con-the-space-m-of-fully-marked-1-1-graded-chinese-characters. -/
theorem fullyMarkedRepresentation_fin_zero (σ : (Equiv.Perm (Fin 0))ᵐᵒᵖ) :
    JacobiSpace.fullyMarkedRepresentation ℚ 0 σ = 1 := by
  rw [Subsingleton.elim σ 1, map_one]

/-- `t ↦ t⁻¹`. Catches the identity substitution. Catalogue:
qt-def-labeled-jacobi-diagram. -/
theorem invert_X (K : Type*) [Field K] : RatFunc.invert K RatFunc.X = RatFunc.X⁻¹ := by
  refine (RatFunc.liftAlgHom_apply _ _ _).trans ?_
  rw [RatFunc.num_X, RatFunc.denom_X, Polynomial.aeval_X, map_one, div_one]

/-- AS is a sign: an AS pair sums to `0` in `A^S(∅;R)`. Catches AS as `D = D'` and a space
that is not quotiented. Catalogue: qt-def-labeled-jacobi-diagram. -/
theorem as_add_eq_zero {S : Subring (RatFunc ℚ)} (D D' : RatLabeledJacobiDiagram ℚ S) (v : ℕ)
    (hv : .inner v 0 ∈ D.1.ends)
    (h : D.IsRelabel (Equiv.swap (.inner v 1) (.inner v 2)) D') :
    (Submodule.Quotient.mk (.single D 1) + Submodule.Quotient.mk (.single D' 1) :
      LabeledJacobiSpace ℚ S) = 0 := by
  rw [← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (RatLabeledJacobiDiagram.Relator.as hv h)

/-- The theta graph with every label `1`. -/
def labeledTheta (A : RatFunc ℚ) : RatLabeledJacobiDiagram ℚ (RatFunc.laurentAdjoinInv A) where
  toJacobiDiagram := theta
  label _ := 1
  label_mem _ _ := one_mem _
  label_pair _ _ := (map_one _).symm

/-- The theta graph with its three edges oriented from vertex `0` to vertex `1` and labelled `t`:
the half-edges at `0` read `t`, those at `1` read `t⁻¹`. -/
def orientedTheta : RatLabeledJacobiDiagram ℚ (RatFunc.laurentAdjoinInv 1) where
  toJacobiDiagram := theta
  label := fun | .inner 0 _ => RatFunc.X | _ => RatFunc.X⁻¹
  label_mem e _ := by
    rcases e with ⟨_ | _, _⟩ | _ | _ <;> exact Algebra.subset_adjoin (by simp)
  label_pair e he := by
    simp only [theta, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [theta, invert_X, map_inv₀]

/-- An edge labelled `t` read from one end is `t⁻¹` read from the other. Catches a labeling where
both ends carry the same label (no orientation reversal). Catalogue:
qt-def-labeled-jacobi-diagram. -/
theorem exists_label_ne_across_edge :
    ∃ D : RatLabeledJacobiDiagram ℚ (RatFunc.laurentAdjoinInv 1), D.1 = theta ∧
      D.label (.inner 0 0) = RatFunc.X ∧ D.label (.inner 1 0) = RatFunc.X⁻¹ :=
  ⟨orientedTheta, rfl, rfl, rfl⟩

/-- The labels lie in the given ring: no edge has the label `t` when all labels are integers.
Catalogue: qt-def-labeled-jacobi-diagram. -/
theorem label_ne_X {D : RatLabeledJacobiDiagram ℚ ⊥} {e} (he : e ∈ D.1.ends) :
    D.label e ≠ RatFunc.X := fun h => by
  obtain ⟨n, hn⟩ := Subring.mem_bot.1 (D.label_mem e he)
  have h1 : (n : Polynomial ℚ) = Polynomial.X := RatFunc.algebraMap_injective ℚ <| by
    rw [map_intCast, hn, h, RatFunc.algebraMap_X]
  have h2 := congrArg (Polynomial.eval 0) h1
  have h3 := congrArg (Polynomial.eval 1) h1
  simp only [Polynomial.eval_intCast, Polynomial.eval_X] at h2 h3
  exact zero_ne_one (h2.symm.trans h3)

/-- A relabeling carries each label along. Catches a relabeling that forgets the labels. Catalogue: qt-def-labeled-jacobi-diagram. -/
theorem IsRelabel.label_eq {S : Subring (RatFunc ℚ)} {σ} {D D' : RatLabeledJacobiDiagram ℚ S}
    (h : RatLabeledJacobiDiagram.IsRelabel σ D D') {e} (he : e ∈ D.1.ends) :
    D'.label (σ e) = D.label e :=
  h.2 e he

/-- Diagrams agreeing off an edge have the same graph. Catches an `AgreeOff` that only compares
labels. Catalogue: qt-def-labeled-jacobi-diagram. -/
theorem AgreeOff.graph_eq {S : Subring (RatFunc ℚ)} {h} {D D' : RatLabeledJacobiDiagram ℚ S}
    (hD : RatLabeledJacobiDiagram.AgreeOff h D D') : D.1 = D'.1 :=
  hD.1

/-- An edge labelled `0` kills the class in `A^S(∅;R)`. Degenerate case. Catches a space without
the `smul` relator, or without its `r = 0` instance of multilinearity. Catalogue:
qt-def-labeled-jacobi-diagram. -/
theorem mk_eq_zero_of_label_eq_zero {S : Subring (RatFunc ℚ)}
    (D : RatLabeledJacobiDiagram ℚ S) {h} (hh : h ∈ D.1.ends) (h0 : D.label h = 0) :
    (Submodule.Quotient.mk (.single D 1) : LabeledJacobiSpace ℚ S) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero]
  have hr := RatLabeledJacobiDiagram.Relator.smul (D := D) (D' := D) (h := h) (0 : ℚ)
    ⟨rfl, hh, fun _ _ _ _ => rfl⟩ (by rw [h0, mul_zero])
  rw [zero_smul, sub_zero] at hr
  exact Submodule.subset_span hr

/-- No renaming carries the `t`-labelled theta to the all-`1` theta: a relabeling carries each
label along, and `orientedTheta` reads `t` at `.inner 0 0` where `labeledTheta 1` reads `1`.
Catches a relabeling that forgets the labels, under which the iso relator would identify
every labelling of a graph. Catalogue: qt-def-labeled-jacobi-diagram. -/
theorem not_isRelabel_orientedTheta_labeledTheta
    (σ : Equiv.Perm (JacobiDiagram.HalfEdge (.twist 0) Empty)) :
    ¬ RatLabeledJacobiDiagram.IsRelabel σ orientedTheta (labeledTheta 1) := by
  rintro ⟨-, h⟩
  have h0 := h (.inner 0 0) (by simp [orientedTheta, theta])
  have h1 := congrArg RatFunc.num h0
  simp only [labeledTheta, orientedTheta, RatFunc.num_one, RatFunc.num_X] at h1
  exact Polynomial.X_ne_C (1 : ℚ) (by rw [← h1, Polynomial.C_1])

/-- `1/A ∈ ℚ[t^±1, 1/A]`. Catches a label ring without `1/A`. Catalogue:
qt-con-map-from-labeled-jacobi-diagrams-to-b. -/
theorem inv_mem_laurentAdjoinInv (A : RatFunc ℚ) : A⁻¹ ∈ RatFunc.laurentAdjoinInv A :=
  Algebra.subset_adjoin (by simp)

/-- The theta graph with a power series on each edge, drawn like `theta`: the edge `k` runs from
the half-edge `k` of the vertex `0` to the half-edge `k` of the vertex `1`. -/
def markedTheta (f : Fin 3 → PowerSeries ℚ) : Jacobi.MarkedOpenDiagram ℚ where
  V := Fin 2
  E := Fin 3
  glue := Sum.elim (fun x => .inr (x.2, x.1)) fun y => .inl (y.2, y.1)
  glue_glue := by decide
  glue_slot := by decide
  glue_end := by decide
  series := f

/-- The vertices of `markedTheta` are those of `theta`. -/
def thetaVertices :
    Fin 2 ≃ {v : ℕ // JacobiDiagram.HalfEdge.inner v 0 ∈ theta.ends} where
  toFun v := ⟨v, by fin_cases v <;> simp [theta]⟩
  invFun v := ⟨v.1, by
    have := v.2
    simp only [theta, Finset.mem_insert, Finset.mem_singleton, JacobiDiagram.HalfEdge.inner.injEq]
      at this
    omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A labelling of the theta graph is expanded on the same graph with the series of its three
labels, read at the vertex `0`. -/
theorem isExpansion_markedTheta {S : Subring (RatFunc ℚ)} (D : RatLabeledJacobiDiagram ℚ S)
    (hD : D.1 = theta) (f : Fin 3 → PowerSeries ℚ)
    (hf : ∀ k, f k * Polynomial.aeval (PowerSeries.exp ℚ) (D.label (.inner 0 k)).denom =
      Polynomial.aeval (PowerSeries.exp ℚ) (D.label (.inner 0 k)).num) :
    ComplementaryLemmas.IsExpansion D (markedTheta f) := by
  obtain ⟨D, l, hl, hl'⟩ := D
  obtain rfl : D = theta := hD
  exact ⟨thetaVertices, fun k => ⟨(0 : Fin 2), k, (1 : Fin 2), k, rfl, rfl, rfl, hf k⟩⟩

/-- In degree `1` the series of the theta graph with all marks `1` is the theta graph itself.
Catalogue: qt-con-map-from-labeled-jacobi-diagrams-to-b. -/
theorem coeff_one_fullExpand_markedTheta :
    PowerSeries.coeff 1 (ComplementaryLemmas.fullExpand (markedTheta 1)).1 =
      Jacobi.FullOpenSpace.cls ℚ ((markedTheta 1).attachGraph 0) := by
  rw [ComplementaryLemmas.fullExpand, PowerSeries.coeff_mk, Finset.sum_eq_single 0]
  · rw [Finset.prod_eq_one fun e _ => PowerSeries.coeff_zero_one, one_smul]
  · intro n hn hne
    have h : 2 + 2 * ∑ e, n e = 2 * 1 := (Finset.mem_filter.1 hn).2
    exact absurd (funext fun e => (Finset.sum_eq_zero_iff.1 (by omega)) e (Finset.mem_univ e)) hne
  · refine fun h => absurd (Finset.mem_filter.2 ⟨by simp, ?_⟩) h
    change 2 + 2 * ∑ e : Fin 3, 0 = 2 * 1
    simp

/-- The empty uni-trivalent graph. -/
def emptyGraph (α : Type*) : UniTrivalentGraph α where
  HalfEdge := Empty
  pair e := e.elim
  pair_pair e := e.elim
  pair_ne e := e.elim
  rot e := e.elim
  rot_rot_rot e := e.elim
  foot e := e.elim
  rot_eq_of_foot e := e.elim
  foot_injective e := e.elim

/-- The empty graph has degree `0`. -/
theorem emptyGraph_degree (α : Type*) : (emptyGraph α).degree = 0 := by
  have : IsEmpty (emptyGraph α).HalfEdge := inferInstanceAs (IsEmpty Empty)
  simp [UniTrivalentGraph.degree, Finset.univ_eq_empty]

/-- The empty graph is a generator of degree `0`. -/
theorem emptyGraph_isGenerator (l : ℕ) : UniTrivalentGraph.IsGenerator (𝒪 l) 0 (emptyGraph _) :=
  ⟨⟨fun h => Empty.elim h, fun h => Empty.elim h⟩,
    emptyGraph_degree _, fun h => Empty.elim h⟩

/-- For `Δ = 1` the label ring is `ℚ[t^±1]`. Catches a ring without `t⁻¹`. Catalogue:
qt-def-kricker-s-rational-z-invariant. -/
theorem laurentAdjoinInv_one : RatFunc.laurentAdjoinInv 1 =
    (Algebra.adjoin ℚ {RatFunc.X, (RatFunc.X : RatFunc ℚ)⁻¹}).toSubring := by
  unfold RatFunc.laurentAdjoinInv
  congr 1
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono ?_)
  · rintro x (rfl | rfl | rfl)
    · exact Algebra.subset_adjoin (by simp)
    · exact Algebra.subset_adjoin (by simp)
    · rw [inv_one]; exact Subalgebra.one_mem _
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto

section EmptyDiagram

variable {X : TangleSkeleton} {Y : Type*}

/-- A diagram without half-edges is the empty diagram: `pair` is then forced to be the
identity. -/
theorem eq_empty_of_ends_eq_empty {D : JacobiDiagram X Y} (h : D.ends = ∅) :
    D = JacobiDiagram.empty X Y := by
  ext e
  · simp [h, JacobiDiagram.empty]
  · exact congrFun (funext fun e => (D.pair_eq_self e).2 (by simp [h])) e

/-- The empty diagram has degree `0`. -/
theorem degree_empty : (JacobiDiagram.empty X Y).degree = 0 := by
  simp [JacobiDiagram.degree, JacobiDiagram.empty]

/-- The empty diagram is neutral for the disjoint union of diagrams. -/
theorem isDisjUnion_empty_left (D : JacobiDiagram X Y) :
    JacobiDiagram.IsDisjUnion (JacobiDiagram.empty X Y) D D :=
  ⟨by simp [JacobiDiagram.empty], fun e => by simp [JacobiDiagram.empty],
    fun e he => by simp [JacobiDiagram.empty] at he, fun _ _ => rfl⟩

/-- The class of the empty diagram is the unit of the algebra of Jacobi diagrams (whose product
is the disjoint union). -/
theorem mk_empty_eq_one (L : Type*) :
    RingQuot.mkAlgHom ℚ (JacobiDiagram.AlgRel ℚ L)
      (FreeAlgebra.ι ℚ (JacobiDiagram.empty (.twist 0) L)) = 1 := by
  rw [RingQuot.mkAlgHom_rel ℚ (JacobiDiagram.AlgRel.empty rfl), map_one]

/-- A relabelling carries the half-edges of one diagram onto those of the other. -/
theorem card_ends_of_isRelabel {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : JacobiDiagram.IsRelabel σ D D') : D'.ends.card = D.ends.card := by
  have hmem : ∀ x, σ x ∈ D'.ends ↔ x ∈ D.ends := fun x => by
    rw [← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, h, σ.apply_eq_iff_eq]
  have hends : D'.ends = D.ends.map σ.toEmbedding := Finset.ext fun e => by
    rw [Finset.mem_map_equiv, ← hmem, Equiv.apply_symm_apply]
  rw [hends, Finset.card_map]

/-- A half-edge that its partner differs from lies in the diagram. -/
theorem mem_ends_of_pair_ne {D : JacobiDiagram X Y} {e : HalfEdge X Y} (h : D.pair e ≠ e) :
    e ∈ D.ends :=
  by_contra fun hn => h ((D.pair_eq_self e).2 hn)

variable (X Y) in
/-- The functional on formal combinations of diagrams reading off the coefficient of the empty
diagram. -/
def emptyCoeff : (JacobiDiagram X Y →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ fun D => if D.ends.card = 0 then 1 else 0

theorem emptyCoeff_single (D : JacobiDiagram X Y) :
    emptyCoeff X Y (.single D 1) = if D.ends.card = 0 then 1 else 0 := by
  simp [emptyCoeff]

/-- No relator involves the empty diagram with a nonzero total coefficient: `emptyCoeff` kills the
relators. -/
theorem emptyCoeff_relator {r : JacobiDiagram X Y →₀ ℚ} (hr : JacobiDiagram.Relator ℚ true r) :
    emptyCoeff X Y r = 0 := by
  rcases hr with ⟨⟨σ, hσ, -⟩⟩ | ⟨-, ⟨v, hv, hσ⟩⟩ | ⟨-, ⟨u, w, huw, hp, h12, h23⟩⟩ |
    ⟨⟨v, j, t, t', -, hp, -, hTU, -⟩⟩
  · rw [map_sub, emptyCoeff_single, emptyCoeff_single, card_ends_of_isRelabel hσ, sub_self]
  · have h3 := Finset.card_pos.2 ⟨_, hv⟩
    have h3' := card_ends_of_isRelabel hσ
    rw [map_add, emptyCoeff_single, emptyCoeff_single, if_neg (by omega), if_neg (by omega),
      add_zero]
  · have hmem : HalfEdge.inner u 0 ∈ (_ : JacobiDiagram X Y).ends :=
      mem_ends_of_pair_ne (by rw [hp]; simp [huw.symm])
    have h3 := Finset.card_pos.2 ⟨_, hmem⟩
    have h2 := card_ends_of_isRelabel h12
    have h3' := card_ends_of_isRelabel h23
    rw [map_add, map_add, emptyCoeff_single, emptyCoeff_single, emptyCoeff_single,
      if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero, add_zero]
  · have hmem : HalfEdge.inner v 0 ∈ (_ : JacobiDiagram X Y).ends :=
      mem_ends_of_pair_ne (by rw [hp]; simp)
    have h3 := Finset.card_pos.2 ⟨_, hmem⟩
    have hTU' := card_ends_of_isRelabel hTU
    rw [map_add, map_sub, emptyCoeff_single, emptyCoeff_single, emptyCoeff_single,
      if_neg (by omega), hTU', zero_sub, neg_add_cancel]

/-- The class of the empty diagram is outside `A(S¹)_conn`, not only outside its spanning set:
the coefficient of the empty diagram is a functional on `A(X)` that vanishes on every connected
diagram and is `1` on the empty one. -/
theorem mk_empty_notMem_connectedPart :
    (Submodule.Quotient.mk (.single (JacobiDiagram.empty X Y) 1) : JacobiSpace ℚ X Y) ∉
      JacobiSpace.connectedPart ℚ X Y := by
  intro h
  let φ : JacobiSpace ℚ X Y →ₗ[ℚ] ℚ := Submodule.liftQ _ (emptyCoeff X Y) <|
    Submodule.span_le.2 fun _ hr => LinearMap.mem_ker.2 (emptyCoeff_relator hr)
  have hle : JacobiSpace.connectedPart ℚ X Y ≤ LinearMap.ker φ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, hD, rfl⟩
    refine LinearMap.mem_ker.2 ?_
    change emptyCoeff _ _ (.single D 1) = 0
    rw [emptyCoeff_single, if_neg (Finset.card_pos.2 hD.1).ne']
  have h1 : emptyCoeff _ _ (.single (JacobiDiagram.empty X Y) 1) = 0 := LinearMap.mem_ker.1 (hle h)
  rw [emptyCoeff_single, if_pos (by simp [JacobiDiagram.empty])] at h1
  exact one_ne_zero h1

/-- The class of two chords side by side on the circle is outside `A(S¹)_conn`. The circle is not
part of the graph of a diagram and does not join the feet that lie on it, so the two chords are
two components; and there is a functional on `A(S¹)` that vanishes on every connected diagram
and is `1` on the two chords: it adds up the coefficients of the diagrams made of two edges
without trivalent vertex. So `A(S¹)_conn` is smaller than the span of the non-empty diagrams, and
than the span of the diagrams that are connected once the circle is added. -/
theorem mk_twoChords_notMem_connectedPart :
    (Submodule.Quotient.mk (.single JacobiDiagram.twoChords 1) :
      JacobiSpace ℚ JacobiDiagram.WilsonLoop Empty) ∉
        JacobiSpace.connectedPart ℚ JacobiDiagram.WilsonLoop Empty := by
  obtain ⟨φ, hφ, h1⟩ := JacobiDiagram.exists_functional_twoChords
  intro h
  have hle : JacobiSpace.connectedPart ℚ JacobiDiagram.WilsonLoop Empty ≤ LinearMap.ker φ :=
    Submodule.span_le.2 (by rintro _ ⟨D, hD, rfl⟩; exact LinearMap.mem_ker.2 (hφ D hD))
  have h0 := LinearMap.mem_ker.1 (hle h)
  rw [h1] at h0
  exact one_ne_zero h0

/-- The augmentation of the algebra of Jacobi diagrams: the empty diagram goes to `1`, every
other diagram to `0`. -/
def augmentation (L : Type*) : JacobiAlgebra ℚ L →ₐ[ℚ] ℚ :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ fun D : JacobiDiagram (.twist 0) L =>
    if D.ends.card = 0 then (1 : ℚ) else 0, by
    intro x y h
    cases h with
    | @union D E F hu =>
      obtain ⟨hdj, hF, -, -⟩ := hu
      have hcard : F.ends.card = D.ends.card + E.ends.card := by
        classical
        rw [← Finset.card_union_of_disjoint hdj]
        exact congrArg Finset.card (Finset.ext fun e => by rw [hF, Finset.mem_union])
      rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply,
        hcard]
      by_cases hD : D.ends.card = 0 <;> by_cases hE : E.ends.card = 0 <;> simp [hD, hE]
    | empty hD =>
      rw [FreeAlgebra.lift_ι_apply, map_one, if_pos (by rw [hD, Finset.card_empty])]
    | @relator r hr =>
      rw [map_zero]
      have key : ∀ s : JacobiDiagram (.twist 0) L →₀ ℚ,
          FreeAlgebra.lift ℚ (fun D : JacobiDiagram (.twist 0) L =>
            if D.ends.card = 0 then (1 : ℚ) else 0)
            (Finsupp.linearCombination ℚ (FreeAlgebra.ι ℚ) s) = emptyCoeff _ _ s := fun s => by
        induction s using Finsupp.induction_linear with
        | zero => simp
        | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
        | single D a =>
          rw [Finsupp.linearCombination_single, map_smul, FreeAlgebra.lift_ι_apply, emptyCoeff,
            Finsupp.linearCombination_single]
      rw [key, emptyCoeff_relator hr]⟩

theorem augmentation_mk {L : Type*} (D : JacobiDiagram (.twist 0) L) :
    augmentation L (RingQuot.mkAlgHom ℚ (JacobiDiagram.AlgRel ℚ L) (FreeAlgebra.ι ℚ D)) =
      if D.ends.card = 0 then 1 else 0 := by
  rw [augmentation, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- The unit of the algebra `B` of open Jacobi diagrams (the class of the empty diagram) is not in
its connected part: the augmentation vanishes on the connected diagrams and on the diagrams of
positive degree, and is `1` on the unit. -/
theorem one_notMem_connectedPart :
    (1 : OpenJacobiAlgebra ℚ) ∉ OpenJacobiAlgebra.connectedPart ℚ := by
  intro h
  rw [OpenJacobiAlgebra.connectedPart, JacobiAlgebra.completedSpan, Submodule.mem_iInf] at h
  obtain ⟨y, hy, hy1⟩ := Submodule.mem_comap.1 (h 1)
  have hy0 : augmentation Unit y = 0 := by
    have hle : Submodule.span ℚ ((fun D => RingQuot.mkAlgHom ℚ (JacobiDiagram.AlgRel ℚ Unit)
        (FreeAlgebra.ι ℚ D)) '' {D : JacobiDiagram (.twist 0) Unit | D.IsConnected}) ≤
        LinearMap.ker (augmentation Unit).toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨D, hD, rfl⟩
      refine LinearMap.mem_ker.2 ?_
      change augmentation Unit _ = 0
      rw [augmentation_mk, if_neg (Finset.card_pos.2 hD.1).ne']
    exact LinearMap.mem_ker.1 (hle hy)
  have hker : JacobiAlgebra.degreeIdeal ℚ Unit 1 ≤ RingHom.ker (augmentation Unit).toRingHom := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨D, hD, rfl⟩
    refine (RingHom.mem_ker).2 ?_
    change augmentation Unit _ = 0
    rw [augmentation_mk, if_neg]
    intro h0
    have hD' : 1 ≤ D.degree := hD
    rw [JacobiDiagram.degree, Finset.card_eq_zero.1 h0] at hD'
    simp at hD'
  have hsub : y - 1 ∈ JacobiAlgebra.degreeIdeal ℚ Unit 1 := by
    have h1 : (Ideal.Quotient.mkₐ ℚ (JacobiAlgebra.degreeIdeal ℚ Unit 1)) y = 1 := hy1
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
    exact h1
  have h2 : augmentation Unit (y - 1) = 0 := (RingHom.mem_ker).1 (hker hsub)
  rw [map_sub, map_one, hy0] at h2
  norm_num at h2

end EmptyDiagram

end KontsevichBasicSanity
