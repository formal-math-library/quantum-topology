import Canon.Topology.Knot.BottomTangle.Hopf

open TensorProduct CompletedTensorProduct FundamentalTangle BottomTangleDiagram

noncomputable section

local notation "│" => Sum.inl FundamentalTangle.vertical
local notation "⌢" => Sum.inl FundamentalTangle.localMax
local notation "⌣" => Sum.inl FundamentalTangle.localMin

namespace BottomTangleHopfSanity

/-- The trivial arc with a zigzag on its right leg. -/
def zigzagDiagram : BottomTangleDiagram 1 where
  rows := [[.localMax], [.vertical, .localMax, .vertical], [.vertical, .vertical, .localMin]]
  widths := by decide
  ends := by decide
  covers := by decide

/-- The trivial arc followed by an identity row. -/
def straightDiagram : BottomTangleDiagram 1 where
  rows := [[.localMax], [.vertical, .vertical]]
  widths := by decide
  ends := by decide
  covers := by decide

/-- The trivial arc with one positive kink (framing `+1`). -/
def curlDiagram : BottomTangleDiagram 1 where
  rows := [[.localMax], [.vertical, .localMax, .vertical], [.vertical, .vertical, .positive],
    [.vertical, .localMin, .vertical]]
  widths := by decide
  ends := by decide
  covers := by decide

/-- The empty bottom tangle diagram. -/
def emptyDiagram : BottomTangleDiagram 0 where
  rows := []
  widths := by decide
  ends := by decide
  covers := by decide

/-- Whether a piece is a crossing. -/
def isCross {m : ℕ} : DiagramPiece m → Bool :=
  Sum.elim (fun t => t == .positive || t == .negative) fun _ => false

/-- The number of crossings of a list of rows. -/
def crossCount {m : ℕ} (ls : List (List (DiagramPiece m))) : ℕ :=
  (ls.map fun row => row.countP isCross).sum

theorem crossCount_append {m : ℕ} (ls ls' : List (List (DiagramPiece m))) :
    crossCount (ls ++ ls') = crossCount ls + crossCount ls' := by
  simp only [crossCount, List.map_append, List.sum_append]

theorem crossCount_whisker {m : ℕ} (l r : ℕ) (M : List (List (DiagramPiece m))) :
    crossCount (DiagramPiece.whisker l r M) = crossCount M := by
  simp only [crossCount, isCross, DiagramPiece.whisker, List.append_assoc, List.map_map,
    Function.comp_def, List.countP_append, List.countP_replicate, Sum.elim_inl, Bool.or_eq_true,
    beq_iff_eq, reduceCtorEq, or_self, ↓reduceIte, add_zero, zero_add]

/-- Every move preserves the parity of the number of crossings. -/
theorem move_parity {m : ℕ} {M M' : List (List (DiagramPiece m))} (h : DiagramPiece.Move M M') :
    crossCount M % 2 = crossCount M' % 2 := by
  cases h
  case interchange p q =>
    simp only [crossCount, isCross, List.map_cons, List.countP_append, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, List.countP_replicate, Sum.elim_inl, Bool.or_eq_true,
      beq_iff_eq, reduceCtorEq, or_self, ↓reduceIte, zero_add]
  case interchange' p q =>
    simp only [crossCount, isCross, List.map_cons, List.countP_append, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, List.countP_replicate, Sum.elim_inl, Bool.or_eq_true,
      beq_iff_eq, reduceCtorEq, or_self, ↓reduceIte, zero_add]
    omega
  case unit w =>
    simp only [crossCount, isCross, List.map_nil, List.sum_nil, Nat.zero_mod, List.map_cons,
      List.countP_replicate, Sum.elim_inl, Bool.or_eq_true, beq_iff_eq, reduceCtorEq, or_self,
      ↓reduceIte, List.sum_cons, add_zero]
  all_goals first | rfl | (rename_i ε; cases ε <;> first | rfl |
    simp (config := { decide := true }) only [crossCount, isCross, FundamentalTangle.cross,
      ↓reduceIte, List.map_cons, Sum.elim_inl, BEq.rfl, Bool.or_true, Bool.true_or,
      List.countP_cons_of_pos, List.countP_cons_of_neg, List.countP_nil, zero_add, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Nat.reduceAdd, Nat.mod_self, Bool.or_eq_true,
      not_false_eq_true, Nat.zero_mod])

/-- Every step preserves the parity of the number of crossings. -/
theorem step_parity {m : ℕ} {ls ls' : List (List (DiagramPiece m))}
    (h : DiagramPiece.Step ls ls') : crossCount ls % 2 = crossCount ls' % 2 := by
  obtain ⟨A, B, M, M', l, r, hM, rfl, rfl⟩ := h
  have := move_parity hM
  simp only [crossCount_append, crossCount_whisker]
  omega

/-- (Bottom tangle, trivial bottom tangle) The arc with a zigzag is the trivial bottom tangle. -/
theorem zigzag_eq_trivial : (Quot.mk _ zigzagDiagram : BottomTangle 1) = BottomTangle.trivial :=
  (Quot.sound ⟨[[⌢]], [], _, _, 1, 0, .zigzag, rfl, rfl⟩ :
      (Quot.mk _ zigzagDiagram : BottomTangle 1) = Quot.mk _ straightDiagram).trans
    (Quot.sound ⟨[[⌢]], [], [], _, 0, 0, .unit 2, rfl, rfl⟩).symm

/-- (Bottom tangle, trivial bottom tangle) The `+1`-framed arc is not the trivial bottom tangle:
isotopy is framed. -/
theorem curl_ne_trivial : (Quot.mk _ curlDiagram : BottomTangle 1) ≠ BottomTangle.trivial := by
  intro h
  have := congrArg (Quot.lift (fun D : BottomTangleDiagram 1 =>
    crossCount (D.rows.map (List.map (Sum.inl (β := Fin 1 × Bool)))) % 2)
    fun _ _ hs => step_parity hs) h
  revert this
  decide

/-- A cap, then a second cap beside a positive crossing on the first cap's legs, in one row. -/
def exchangeDiagram : BottomTangleDiagram 2 where
  rows := [[.localMax], [.localMax, .positive]]
  widths := by decide
  ends := by decide
  covers := by decide

/-- `exchangeDiagram` with the new cap drawn above the crossing (left-first height order). -/
def exchangeLeftDiagram : BottomTangleDiagram 2 where
  rows := [[.localMax], [.localMax, .vertical, .vertical], [.vertical, .vertical, .positive]]
  widths := by decide
  ends := by decide
  covers := by decide

/-- `exchangeDiagram` with the crossing drawn above the new cap (right-first height order). -/
def exchangeRightDiagram : BottomTangleDiagram 2 where
  rows := [[.localMax], [.positive], [.localMax, .vertical, .vertical]]
  widths := by decide
  ends := by decide
  covers := by decide

/-- (Bottom tangle) A planar height exchange of two disjoint pieces is an isotopy: the left-first
and right-first orders of a cap beside a crossing are the same bottom tangle. -/
theorem heightExchange_eq :
    (Quot.mk _ exchangeLeftDiagram : BottomTangle 2) = Quot.mk _ exchangeRightDiagram :=
  (Quot.sound ⟨[[⌢]], [], _, _, 0, 0, .interchange [⌢] [Sum.inl .positive], rfl, rfl⟩ :
      (Quot.mk _ exchangeDiagram : BottomTangle 2) = Quot.mk _ exchangeLeftDiagram).symm.trans
    (Quot.sound ⟨[[⌢]], [], _, _, 0, 0, .interchange' [⌢] [Sum.inl .positive], rfl, rfl⟩)

/-- (Trivial bottom tangle) The trivial bottom tangle is its own mirror image. -/
theorem trivial_isMirror_self : BottomTangle.trivial.IsMirror BottomTangle.trivial :=
  ⟨_, _, rfl, rfl, rfl⟩

/-- (Mirror image, negative clasp) `C₋` is the mirror image of `c₊`. -/
theorem isMirror_cPlus_cMinus : cPlus.IsMirror cMinus := by
  unfold BottomTangleDiagram.IsMirror; decide

/-- (Mirror image) Being the mirror image is symmetric: mirroring twice is the identity. -/
theorem isMirror_symm {n : ℕ} {D D' : BottomTangleDiagram n} (h : D.IsMirror D') :
    D'.IsMirror D := by
  have hm : ∀ t : FundamentalTangle, t.mirror.mirror = t := by intro t; cases t <;> rfl
  unfold BottomTangleDiagram.IsMirror at *
  rw [h]
  simp only [List.map_map, Function.comp_def, hm, List.map_id_fun', id_eq]

/-- (Mirror image) `c₊`, which has crossings, is not its own mirror image diagram. -/
theorem not_isMirror_cPlus_self : ¬ cPlus.IsMirror cPlus := by
  unfold BottomTangleDiagram.IsMirror; decide

/-- (Negative clasp) Both crossings of `C₋` are negative. -/
theorem cMinus_crossings : cMinus.crossings = [.negative, .negative] := by decide

/-- (Negative clasp) The linking number of `C₋` is minus that of `c₊`, which is nonzero. -/
theorem cMinus_linking :
    cMinus.linkingMatrix 0 1 = -cPlus.linkingMatrix 0 1 ∧ cPlus.linkingMatrix 0 1 ≠ 0 := by
  decide

/-- Whether a piece is a bead. -/
def isBead {m : ℕ} : DiagramPiece m → Bool := Sum.elim (fun _ => false) fun _ => true

/-- The number of beads of a list of rows. -/
def beadCount {m : ℕ} (ls : List (List (DiagramPiece m))) : ℕ := ls.flatten.countP isBead

theorem beadCount_append {m : ℕ} (ls ls' : List (List (DiagramPiece m))) :
    beadCount (ls ++ ls') = beadCount ls + beadCount ls' := by
  simp only [beadCount, List.flatten_append, List.countP_append]

theorem beadCount_whisker {m : ℕ} (l r : ℕ) (M : List (List (DiagramPiece m))) :
    beadCount (DiagramPiece.whisker l r M) = beadCount M := by
  simp only [beadCount, isBead, DiagramPiece.whisker, List.append_assoc, List.countP_flatten,
    List.map_map, Function.comp_def, List.countP_append, List.countP_replicate, Sum.elim_inl,
    Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]

/-- Every move preserves the number of beads. -/
theorem move_beadCount {m : ℕ} {M M' : List (List (DiagramPiece m))}
    (h : DiagramPiece.Move M M') : beadCount M = beadCount M' := by
  cases h
  case interchange p q =>
    simp only [beadCount, isBead, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.countP_append, List.append_assoc, List.countP_replicate, Sum.elim_inl,
      Bool.false_eq_true, ↓reduceIte, zero_add]
  case interchange' p q =>
    simp only [beadCount, isBead, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.countP_append, List.append_assoc, List.countP_replicate, Sum.elim_inl,
      Bool.false_eq_true, ↓reduceIte, zero_add]
    omega
  case unit w =>
    simp only [beadCount, isBead, List.flatten_nil, List.countP_nil, List.flatten_cons,
      List.append_nil, List.countP_replicate, Sum.elim_inl, Bool.false_eq_true, ↓reduceIte]
  all_goals rfl

/-- Every step preserves the number of beads. -/
theorem step_beadCount {m : ℕ} {ls ls' : List (List (DiagramPiece m))}
    (h : DiagramPiece.Step ls ls') : beadCount ls = beadCount ls' := by
  obtain ⟨A, B, M, M', l, r, hM, rfl, rfl⟩ := h
  simp only [beadCount_append, beadCount_whisker, move_beadCount hM]

theorem countP_isBead {m : ℕ} (l : List (DiagramPiece m)) :
    l.countP isBead = (l.filterMap Sum.getRight?).length := by
  induction l with
  | nil => rfl
  | cons t l ih => rw [List.countP_cons, List.filterMap_cons, ih]; cases t <;> rfl

section Hopf

variable {k : Type*} [Field k] {H : Type*} [Ring H] [Algebra (PowerSeries k) H]
  (𝓗 : TopologicalHopfAlgebra k H) (a b : H) (r : Hˣ)

variable {N : ℕ} (α β : Fin N → H) (r : Hˣ)

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries k)}
local notation "ι" => AdicCompletion.of 𝔥

/-- (Universal invariant) `J = 1` for the trivial bottom tangle (right-to-left turns carry `1`),
for a universal R-matrix given by `a ⊗ b` and a ribbon element `r` of it. -/
theorem isUniversalInvariant_trivial (hR : 𝓗.IsQuasitriangularElement (ι _ (a ⊗ₜ b)))
    (hr : 𝓗.IsRibbonElement (ι _ (a ⊗ₜ b)) r) : 𝓗.IsUniversalInvariant (ι _ (a ⊗ₜ b)) r
    BottomTangleDiagram.trivial (ι _ (PiTensorProduct.tprod (PowerSeries k) fun _ => 1)) := by
  refine ⟨hR, hr, fun m => ?_⟩
  refine ⟨1, fun _ => a, fun _ => b, by simp only [AdicCompletion.coe_eval,
    AdicCompletion.of_apply, Submodule.mkQ_apply, Finset.univ_unique, Fin.default_eq_zero,
    Fin.isValue, Finset.sum_const, Finset.card_singleton, one_smul], ?_⟩
  congr 2
  rw [Fintype.sum_unique]
  congr 1
  funext i
  rw [Subsingleton.elim i 0,
    show BottomTangleDiagram.trivial.word 0 = [.turn true false] by decide]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons,
    TopologicalHopfAlgebra.labelValue, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

/-- (Universal invariant) `J = 1` for the empty bottom tangle, for a universal R-matrix
given by `a ⊗ b` and a ribbon element `r` of it. -/
theorem isUniversalInvariant_empty (hR : 𝓗.IsQuasitriangularElement (ι _ (a ⊗ₜ b)))
    (hr : 𝓗.IsRibbonElement (ι _ (a ⊗ₜ b)) r) :
    𝓗.IsUniversalInvariant (ι _ (a ⊗ₜ b)) r emptyDiagram
    (ι _ (PiTensorProduct.tprod (PowerSeries k) fun _ => 1)) := by
  refine ⟨hR, hr, fun m => ?_⟩
  refine ⟨1, fun _ => a, fun _ => b, by simp only [AdicCompletion.coe_eval,
    AdicCompletion.of_apply, Submodule.mkQ_apply, Finset.univ_unique, Fin.default_eq_zero,
    Fin.isValue, Finset.sum_const, Finset.card_singleton, one_smul], ?_⟩
  congr 2

/-- (Universal invariant) Crossing labels: for a universal R-matrix `R = ∑ⱼ αⱼ ⊗ βⱼ` and a
ribbon element `r` of it, `J_{c₊} = ∑_σ S(α_{σ0}) S(β_{σ1}) ⊗ α_{σ1} β_{σ0}`, the source's
`Σ S(α)S(β') ⊗ α'β` (both positive crossings labelled `(α, β)`, `S` on the upward strings). -/
theorem isUniversalInvariant_cPlus (hR : 𝓗.IsQuasitriangularElement (ι _ (∑ j, α j ⊗ₜ β j)))
    (hr : 𝓗.IsRibbonElement (ι _ (∑ j, α j ⊗ₜ β j)) r) :
    𝓗.IsUniversalInvariant (ι _ (∑ j, α j ⊗ₜ β j)) r cPlus
      (ι _ (∑ σ : Fin cPlus.crossings.length → Fin N, PiTensorProduct.tprod (PowerSeries k)
        ![𝓗.antipode (α (σ ⟨0, by decide⟩)) * 𝓗.antipode (β (σ ⟨1, by decide⟩)),
          α (σ ⟨1, by decide⟩) * β (σ ⟨0, by decide⟩)])) := by
  refine ⟨hR, hr, fun m => ⟨N, α, β, rfl, ?_⟩⟩
  congr 2
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [show cPlus.word 0 = [.crossing 1 1 true, .crossing 0 0 true, .turn true false] by decide]
    simp (config := { decide := true }) only [Fin.isValue, Matrix.cons_val_zero,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
      TopologicalHopfAlgebra.labelValue, List.map_nil, List.prod_cons, List.prod_nil,
      one_mul, mul_one, ↓reduceIte, ↓reduceDIte]
  · rw [show cPlus.word 1 = [.turn true false, .crossing 0 1 false, .crossing 1 0 false] by decide]
    simp (config := { decide := true }) only [Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.map_cons, TopologicalHopfAlgebra.labelValue, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ↓reduceIte, ↓reduceDIte]

/-- (Negative clasp) Crossing labels: for a universal R-matrix `R = ∑ⱼ αⱼ ⊗ βⱼ` and a ribbon
element `r` of it, `J_{C₋} = ∑_σ S(β_{σ0}) S²(α_{σ1}) ⊗ β_{σ1} S(α_{σ0})`: each negative crossing
carries `(β̄, ᾱ) = (β, S(α))` at the spots of `(α, β)`, `S` on the upward strings. -/
theorem isUniversalInvariant_cMinus (hR : 𝓗.IsQuasitriangularElement (ι _ (∑ j, α j ⊗ₜ β j)))
    (hr : 𝓗.IsRibbonElement (ι _ (∑ j, α j ⊗ₜ β j)) r) :
    𝓗.IsUniversalInvariant (ι _ (∑ j, α j ⊗ₜ β j)) r cMinus
      (ι _ (∑ σ : Fin cMinus.crossings.length → Fin N, PiTensorProduct.tprod (PowerSeries k)
        ![𝓗.antipode (β (σ ⟨0, by decide⟩)) * 𝓗.antipode (𝓗.antipode (α (σ ⟨1, by decide⟩))),
          β (σ ⟨1, by decide⟩) * 𝓗.antipode (α (σ ⟨0, by decide⟩))])) := by
  refine ⟨hR, hr, fun m => ⟨N, α, β, rfl, ?_⟩⟩
  congr 2
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [show cMinus.word 0 = [.crossing 1 1 true, .crossing 0 0 true, .turn true false] by decide]
    simp (config := { decide := true }) only [Fin.isValue, Matrix.cons_val_zero,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
      TopologicalHopfAlgebra.labelValue, List.map_nil, List.prod_cons, List.prod_nil,
      one_mul, mul_one, ↓reduceIte, ↓reduceDIte]
  · rw [show cMinus.word 1 = [.turn true false, .crossing 0 1 false, .crossing 1 0 false] by decide]
    simp (config := { decide := true }) only [Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.map_cons, TopologicalHopfAlgebra.labelValue, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ↓reduceIte, ↓reduceDIte]

end Hopf

/-- (Clasp tangle, agreement) `BottomTangleDiagram.cPlus` is the source's clasp `C₊`: two positive
crossings, and with `R = Σ α ⊗ β` in slots `(0, 1)` and `R = Σ α'' ⊗ β''` in slots `(2, 3)` the
labelling rule puts `S(α)S(β'')` on component `0` and `α''β` on component `1`, i.e.
`c = J_{C₊} = Σ S(α)S(β'') ⊗ α''β`.
Catalogue: qt-con-the-bottom-tangle-c. -/
theorem cPlus_agreement (S : QuantumSl2.HopfStructure) (a : ℕ → QuantumSl2.Uh) :
    cPlus.crossings = [.positive, .positive] ∧
      ((cPlus.word 0).reverse.map (Label.eval S a)).prod =
        (S.antipode (a 0)).unop * (S.antipode (a 3)).unop ∧
      ((cPlus.word 1).reverse.map (Label.eval S a)).prod = a 2 * a 1 := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [show cPlus.word 0 = [.crossing 1 1 true, .crossing 0 0 true, .turn true false] by decide]
    simp [Label.eval]
  · rw [show cPlus.word 1 = [.turn true false, .crossing 0 1 false, .crossing 1 0 false] by decide]
    simp [Label.eval]

/-- (Fundamental tangles, agreement) The fundamental tangles are exactly the source's five
pieces, pairwise distinct, with numbers of endpoints on top and bottom: the vertical line
`(1, 1)`, the positive and negative crossings, each `(2, 2)`, the local minimum (cup) `(2, 0)`
and the local maximum (cap) `(0, 2)`.
Catalogue: qt-not-fundamental-tangles-and-the-rule-for-labelling-them-with-ele. -/
theorem fundamentalTangle_agreement :
    (∀ t : FundamentalTangle, t ∈ [.vertical, .positive, .negative, .localMin, .localMax]) ∧
      [FundamentalTangle.vertical, .positive, .negative, .localMin, .localMax].Nodup ∧
      [FundamentalTangle.vertical, .positive, .negative, .localMin, .localMax].map
        FundamentalTangle.arity = [(1, 1), (2, 2), (2, 2), (2, 0), (0, 2)] :=
  ⟨fun t => by cases t <;> simp, by decide, rfl⟩

/-- (Crossing) `cross` reads the sign: `true` is the positive crossing, `false` the negative. -/
theorem cross_values : cross true = .positive ∧ cross false = .negative := ⟨rfl, rfl⟩

/-- (Crossing) The two values are mirror images of each other, and they exhaust the pieces with
two endpoints on each side: a move stated for both signs covers both crossings. -/
theorem cross_not_and_surjective : (∀ ε : Bool, cross (!ε) = (cross ε).mirror) ∧
    ∀ t : FundamentalTangle, t.arity = (2, 2) → ∃ ε, cross ε = t := by
  refine ⟨fun ε => by cases ε <;> rfl, fun t => ?_⟩
  cases t <;> simp [FundamentalTangle.arity, cross]

/-- (Mirror image) `mirror` switches the crossings and fixes the extrema. -/
theorem mirror_values : mirror .positive = .negative ∧ mirror .negative = .positive ∧
    mirror .localMax = .localMax := ⟨rfl, rfl, rfl⟩

/-- (Beads) A bead is a piece of arity `(1, 1)`, like the vertical line, but a different piece. -/
theorem bead_arity_ne_vertical : DiagramPiece.arity (Sum.inr (0, true) : DiagramPiece 1) =
    DiagramPiece.arity (│ : DiagramPiece 1) ∧ (Sum.inr (0, true) : DiagramPiece 1) ≠ │ :=
  ⟨rfl, by decide⟩

/-- (Arity) A bead has arity `(1, 1)`, a crossing `(2, 2)`, a cap `(0, 2)`. -/
theorem arity_values : DiagramPiece.arity (Sum.inr (0, false) : DiagramPiece 1) = (1, 1) ∧
    DiagramPiece.arity (Sum.inl .negative : DiagramPiece 1) = (2, 2) ∧
    DiagramPiece.arity (⌢ : DiagramPiece 1) = (0, 2) := ⟨rfl, rfl, rfl⟩

/-- (Whiskering) One strand on the left and two on the right of a cap. -/
theorem whisker_cap :
    DiagramPiece.whisker 1 2 [[⌢]] = ([[│, ⌢, │, │]] : List (List (DiagramPiece 1))) := rfl

/-- (Whiskering) A straight strand beside a cap is one more end below and one more above, on
whichever side it is put. -/
theorem whisker_cap_widths :
    ((DiagramPiece.whisker 0 1 [[⌢]] : List (List (DiagramPiece 1))).map fun row =>
      ((row.map fun t => t.arity.1).sum, (row.map fun t => t.arity.2).sum)) = [(1, 3)] ∧
    ((DiagramPiece.whisker 1 0 [[⌢]] : List (List (DiagramPiece 1))).map fun row =>
      ((row.map fun t => t.arity.1).sum, (row.map fun t => t.arity.2).sum)) = [(1, 3)] :=
  ⟨rfl, rfl⟩

/-- (Moves) The zigzag is a move. -/
theorem move_zigzag :
    DiagramPiece.Move ([[⌢, │], [│, ⌣]] : List (List (DiagramPiece 1))) [[│]] := .zigzag

/-- (Moves) No move ends in the empty diagram. -/
theorem not_move_nil {m : ℕ} (M : List (List (DiagramPiece m))) : ¬ DiagramPiece.Move M [] := by
  intro h; cases h

/-- (Moves) Removing the zigzag of `[[⌢], [│, ⌢, │], [│, │, ⌣]]` is a step. -/
theorem step_zigzag : DiagramPiece.Step
    ([[⌢], [│, ⌢, │], [│, │, ⌣]] : List (List (DiagramPiece 1))) [[⌢], [│, │]] :=
  ⟨[[⌢]], [], _, _, 1, 0, .zigzag, rfl, rfl⟩

/-- (Moves) No step ends in the empty diagram. -/
theorem not_step_nil {m : ℕ} (ls : List (List (DiagramPiece m))) :
    ¬ DiagramPiece.Step ls [] := by
  rintro ⟨A, B, M, M', l, r, hM, -, h⟩
  have hM' : DiagramPiece.whisker l r M' = [] :=
    (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h.symm).1).2
  exact not_move_nil M (List.map_eq_nil_iff.mp hM' ▸ hM)

/-- (Trivial bottom tangle) The one component of the trivial arc is one right-to-left turn. -/
theorem trivial_word : BottomTangleDiagram.trivial.word 0 = [.turn true false] := by decide

/-- (Bottom tangle) Removing a zigzag is a step of bottom tangle diagrams. -/
theorem step_zigzagDiagram : zigzagDiagram.Step straightDiagram :=
  ⟨[[⌢]], [], _, _, 1, 0, .zigzag, rfl, rfl⟩

/-- (Bottom tangle) No single step removes the kink of `curlDiagram`. -/
theorem not_step_curl_trivial : ¬ curlDiagram.Step BottomTangleDiagram.trivial :=
  fun h => absurd (step_parity h) (by decide)

/-- The `+1`-framed arc as a bottom tangle. -/
def curlTangle : BottomTangle 1 := Quot.mk _ curlDiagram

/-- (Bottom tangle) The `+1`-framed arc is a bottom tangle other than the trivial one. -/
theorem curlTangle_ne_trivial : curlTangle ≠ BottomTangle.trivial := curl_ne_trivial

/-- (Mirror image) `C₋` is the mirror image of `c₊` as bottom tangles. -/
theorem isMirror_cPlus_cMinus_tangle :
    BottomTangle.IsMirror (Quot.mk _ cPlus : BottomTangle 2) (Quot.mk _ cMinus) :=
  ⟨_, _, rfl, rfl, isMirror_cPlus_cMinus⟩

/-- Switching every crossing keeps the number of crossings. -/
theorem crossCount_mirror {m : ℕ} (ls : List (List FundamentalTangle)) :
    crossCount ((ls.map (List.map mirror)).map (List.map (Sum.inl (β := Fin m × Bool)))) =
      crossCount (ls.map (List.map (Sum.inl (β := Fin m × Bool)))) := by
  simp only [crossCount, List.map_map]
  congr 1
  apply List.map_congr_left
  intro row _
  simp only [Function.comp_apply, List.countP_map]
  congr 1
  funext t
  cases t <;> rfl

/-- (Mirror image) The `+1`-framed arc is not the mirror image of the trivial arc: mirroring
keeps the number of crossings, and its parity is a move invariant. -/
theorem not_isMirror_trivial_curl : ¬ BottomTangle.trivial.IsMirror curlTangle := by
  rintro ⟨D, D', hD, hD', hm⟩
  let inv : BottomTangle 1 → ℕ := Quot.lift (fun D : BottomTangleDiagram 1 =>
    crossCount (D.rows.map (List.map (Sum.inl (β := Fin 1 × Bool)))) % 2)
    fun _ _ hs => step_parity hs
  have h1 : crossCount (D.rows.map (List.map (Sum.inl (β := Fin 1 × Bool)))) % 2 =
      crossCount (BottomTangleDiagram.trivial.rows.map
        (List.map (Sum.inl (β := Fin 1 × Bool)))) % 2 := congrArg inv hD
  have h2 : crossCount (D'.rows.map (List.map (Sum.inl (β := Fin 1 × Bool)))) % 2 =
      crossCount (curlDiagram.rows.map (List.map (Sum.inl (β := Fin 1 × Bool)))) % 2 :=
    congrArg inv hD'
  unfold BottomTangleDiagram.IsMirror at hm
  rw [hm, crossCount_mirror] at h2
  have := h1.symm.trans h2
  revert this
  decide

section HopfValues

variable {k : Type*} [Field k] {H : Type*} [Ring H] [Algebra (PowerSeries k) H]
  (𝓗 : TopologicalHopfAlgebra k H) (a b : H) (r : Hˣ)

variable {N : ℕ} (α β : Fin N → H) (r : Hˣ)

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries k)}
local notation "ι" => AdicCompletion.of 𝔥

/-- (Labelling rule) A left-to-right minimum carries `κ`, a left-to-right maximum `S(κ)`, a
right-to-left turn `1`, and the upward string `1` of crossing `0` carries `S(a 1)`. -/
theorem labelValue_values (κ : H) (a : ℕ → H) :
    𝓗.labelValue κ a (.turn false true) = κ ∧ 𝓗.labelValue κ a (.turn true true) =
      𝓗.antipode κ ∧ 𝓗.labelValue κ a (.turn true false) = 1 ∧
      𝓗.labelValue κ a (.crossing 0 1 true) = 𝓗.antipode (a 1) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- (Universal invariant) `J_{C₊} = ∑_σ S(α_{σ0}) S(β_{σ1}) ⊗ α_{σ1} β_{σ0}` for a universal
R-matrix `R = ∑ⱼ αⱼ ⊗ βⱼ` and a ribbon element `r` of it, as a bottom tangle. -/
theorem exists_isUniversalInvariant_cPlus (hR : 𝓗.IsQuasitriangularElement (ι _ (∑ j, α j ⊗ₜ β j)))
    (hr : 𝓗.IsRibbonElement (ι _ (∑ j, α j ⊗ₜ β j)) r) :
    ∃ D, (Quot.mk _ D : BottomTangle 2) = Quot.mk _ cPlus ∧
      𝓗.IsUniversalInvariant (ι _ (∑ j, α j ⊗ₜ β j)) r D
        (ι _ (∑ σ : Fin cPlus.crossings.length → Fin N, PiTensorProduct.tprod (PowerSeries k)
          ![𝓗.antipode (α (σ ⟨0, by decide⟩)) * 𝓗.antipode (β (σ ⟨1, by decide⟩)),
            α (σ ⟨1, by decide⟩) * β (σ ⟨0, by decide⟩)])) :=
  ⟨_, rfl, isUniversalInvariant_cPlus 𝓗 α β r hR hr⟩

/-- (Quantum link invariant) `χ₀ ⊗ χ₁` sends `x₀ ⊗ x₁` to `χ₀(x₀) χ₁(x₁)`. -/
theorem tensorFunctional_tprod (χ : Fin 2 → H →ₗ[PowerSeries k] PowerSeries k)
    (x : Fin 2 → H) :
    TopologicalHopfAlgebra.tensorFunctional χ (PiTensorProduct.tprod (PowerSeries k) x) =
      χ 0 (x 0) * χ 1 (x 1) := by
  simp only [TopologicalHopfAlgebra.tensorFunctional, PiTensorProduct.lift.tprod,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_two]

end HopfValues

/-- (Bottom tangle) Straightening the `+1` kink `[[⌢], [│, ⌢, │], [│, │, ✕₊], [│, ⌣, │]]` to
`[[⌢], [│, │]]` is not one step: the twist move is framed. Catches the twist move replaced
by the unframed Reidemeister I move.
Catalogue: qt-def-bottom-tangle. -/
theorem not_step_curlRows_straight : ¬ DiagramPiece.Step
    ([[⌢], [│, ⌢, │], [│, │, Sum.inl .positive], [│, ⌣, │]] : List (List (DiagramPiece 1)))
    [[⌢], [│, │]] :=
  fun h => absurd (step_parity h) (by decide)

/-- (Bottom tangle) The right-first height order is a move: the cap beside a positive crossing
in one row becomes the crossing above the cap. Catches a definition with the move `interchange'` dropped.
Catalogue: qt-def-bottom-tangle. -/
theorem move_rightFirst_cap_cross : DiagramPiece.Move
    ([[⌢, Sum.inl .positive]] : List (List (DiagramPiece 1)))
    [[Sum.inl .positive], [⌢, │, │]] :=
  .interchange' [⌢] [Sum.inl .positive]

/-- (Labelling rule) For any Hopf structure on `ℚ⟦h⟧`, a left-to-right minimum carries `κ = h`,
not `1`. Catches a definition with the turn directions swapped.
Catalogue: qt-def-universal-quantum-invariant. -/
theorem labelValue_minTurn_rat (𝓗 : TopologicalHopfAlgebra ℚ (PowerSeries ℚ)) :
    𝓗.labelValue PowerSeries.X (fun _ => 0) (.turn false true) = PowerSeries.X := rfl

/-- (Quantum link invariant) `id ⊗ id` on `ℚ⟦h⟧ ⊗ ℚ⟦h⟧` sends `h ⊗ h` to `h²`. Catches a colouring functional
that is the zero map.
Catalogue: qt-def-reshetikhin-turaev-quantum-link-invariant. -/
theorem tensorFunctional_id_rat : TopologicalHopfAlgebra.tensorFunctional (k := ℚ)
    (fun _ : Fin 2 => (LinearMap.id : PowerSeries ℚ →ₗ[PowerSeries ℚ] PowerSeries ℚ))
    (PiTensorProduct.tprod (PowerSeries ℚ) fun _ => PowerSeries.X) = PowerSeries.X ^ 2 := by
  rw [tensorFunctional_tprod, sq]; rfl

/-- (Universal invariant) Crossing labels on the clasp with one positive and one negative
crossing, `[[⌢, ⌢], [│, ✕₊, │], [│, ✕₋, │]]`, for any Hopf structure on `ℚ⟦h⟧^{ℤ/2}`, a
universal R-matrix `R = ∑ⱼ αⱼ ⊗ βⱼ` and a ribbon element `r` of it:
`J = ∑_σ S(α_{σ0}) S²(α_{σ1}) ⊗ β_{σ1} β_{σ0}`. The negative crossing carries
`(β̄, ᾱ) = (β, S(α))` at the spots of `(α, β)`, so component `1` gets a `β` at both crossings.
Catalogue: qt-def-universal-quantum-invariant. -/
theorem isUniversalInvariant_mixedClasp_rat
    (𝓗 : TopologicalHopfAlgebra ℚ (ZMod 2 → PowerSeries ℚ)) {N : ℕ}
    (α β : Fin N → ZMod 2 → PowerSeries ℚ) (r : (ZMod 2 → PowerSeries ℚ)ˣ)
    (hR : 𝓗.IsQuasitriangularElement
      (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries ℚ)}) _ (∑ j, α j ⊗ₜ β j)))
    (hr : 𝓗.IsRibbonElement
      (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries ℚ)}) _ (∑ j, α j ⊗ₜ β j)) r) :
    𝓗.IsUniversalInvariant
      (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries ℚ)}) _ (∑ j, α j ⊗ₜ β j)) r
      ({ rows := [[.localMax, .localMax], [.vertical, .positive, .vertical],
          [.vertical, .negative, .vertical]]
         widths := by decide
         ends := by decide
         covers := by decide } : BottomTangleDiagram 2)
      (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries ℚ)}) _
        (∑ σ : Fin 2 → Fin N, PiTensorProduct.tprod (PowerSeries ℚ)
          ![𝓗.antipode (α (σ 0)) * 𝓗.antipode (𝓗.antipode (α (σ 1))),
            β (σ 1) * β (σ 0)])) := by
  refine ⟨hR, hr, fun m => ⟨N, α, β, rfl, ?_⟩⟩
  congr 2
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [show BottomTangleDiagram.word _ 0 =
      [.crossing 1 1 true, .crossing 0 0 true, .turn true false] by decide]
    simp (config := { decide := true }) only [Fin.isValue, Matrix.cons_val_zero,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
      TopologicalHopfAlgebra.labelValue, List.map_nil, List.prod_cons, List.prod_nil,
      one_mul, mul_one, ↓reduceIte, ↓reduceDIte]
    rfl
  · rw [show BottomTangleDiagram.word _ 1 =
      [.turn true false, .crossing 0 1 false, .crossing 1 0 false] by decide]
    simp (config := { decide := true }) only [Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.map_cons, TopologicalHopfAlgebra.labelValue, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ↓reduceIte, ↓reduceDIte]
    rfl

/-- (Universal invariant) A ribbon element has counit `1`, so for any Hopf structure on `ℚ⟦h⟧`
the unit `-1` is no ribbon element, and at `r = -1` no `J` is the universal invariant of the
trivial arc, whatever `R`. Catches a definition that asks no R-matrix or ribbon law: there `J = 1` is one.
Catalogue: qt-def-universal-quantum-invariant. -/
theorem not_isUniversalInvariant_neg_one_rat (𝓗 : TopologicalHopfAlgebra ℚ (PowerSeries ℚ))
    (R : PowerSeries ℚ ⊗̂[ℚ] PowerSeries ℚ)
    (J : AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries ℚ)})
      (⨂[PowerSeries ℚ]^1 (PowerSeries ℚ))) :
    ¬ 𝓗.IsUniversalInvariant R (-1) BottomTangleDiagram.trivial J := by
  rintro ⟨-, hr, -⟩
  have h := congrArg (PowerSeries.constantCoeff (R := ℚ)) hr.counit_eq
  simp at h
  norm_num at h

/-- (Moves) Reflecting pictures left to right, which reverses each row and switches the crossings,
carries moves to moves, read in one direction or the other.
Catalogue: qt-def-bottom-tangle. -/
theorem move_reflect {m : ℕ} {M M' : List (List (DiagramPiece m))}
    (h : DiagramPiece.Move M M') :
    DiagramPiece.Move (M.map fun row => (row.map (Sum.map mirror id)).reverse)
        (M'.map fun row => (row.map (Sum.map mirror id)).reverse) ∨
      DiagramPiece.Move (M'.map fun row => (row.map (Sum.map mirror id)).reverse)
        (M.map fun row => (row.map (Sum.map mirror id)).reverse) := by
  have hm : ∀ ε, (FundamentalTangle.cross ε).mirror = FundamentalTangle.cross !ε := by
    intro ε; cases ε <;> rfl
  have hv : FundamentalTangle.vertical.mirror = .vertical ∧
      FundamentalTangle.localMax.mirror = .localMax ∧
      FundamentalTangle.localMin.mirror = .localMin := ⟨rfl, rfl, rfl⟩
  have ha : ∀ t : DiagramPiece m, DiagramPiece.arity (Sum.map mirror id t) = t.arity := by
    rintro ((_ | _ | _ | _ | _) | _) <;> rfl
  cases h with
  | interchange p q =>
    left
    simpa [Function.comp_def, List.map_reverse, List.sum_reverse, ha, hv] using
      DiagramPiece.Move.interchange' (q.map (Sum.map mirror id)).reverse
        (p.map (Sum.map mirror id)).reverse
  | interchange' p q =>
    left
    simpa [Function.comp_def, List.map_reverse, List.sum_reverse, ha, hv] using
      DiagramPiece.Move.interchange (q.map (Sum.map mirror id)).reverse
        (p.map (Sum.map mirror id)).reverse
  | unit w => left; simpa [hv] using DiagramPiece.Move.unit (m := m) w
  | zigzag => exact .inl .zigzag'
  | zigzag' => exact .inl .zigzag
  | reidemeister2 ε => left; simpa [hm, hv] using DiagramPiece.Move.reidemeister2 (m := m) !ε
  | reidemeister3 ε =>
    right; simpa [hm, hv] using DiagramPiece.Move.reidemeister3 (m := m) !ε
  | capSlide ε => right; simpa [hm, hv] using DiagramPiece.Move.capSlide (m := m) ε
  | cupSlide ε => right; simpa [hm, hv] using DiagramPiece.Move.cupSlide (m := m) ε
  | twist ε => right; simpa [hm, hv] using DiagramPiece.Move.twist (m := m) !ε
  | beadCross b ε => left; simpa [hm, hv] using DiagramPiece.Move.beadCross' b !ε
  | beadCross' b ε => left; simpa [hm, hv] using DiagramPiece.Move.beadCross b !ε
  | beadMax i d => right; simpa [hv] using DiagramPiece.Move.beadMax i !d
  | beadMin i d => right; simpa [hv] using DiagramPiece.Move.beadMin i !d

/-- (Moves) A strand slid past a maximum meets the other leg of the maximum in a crossing of the
other type; with the type kept, the two pictures are not related by a step.
Catalogue: qt-def-bottom-tangle. -/
theorem not_step_capSlide_sameType : ¬ DiagramPiece.Step
    ([[⌢, │], [│, Sum.inl .positive]] : List (List (DiagramPiece 1)))
    [[│, ⌢], [Sum.inl .positive, │]] := by
  rintro ⟨A, B, M, M', l, r, hM, h, h'⟩
  have hl := congrArg List.length h
  have hl' := congrArg List.length h'
  cases hM <;> simp [DiagramPiece.whisker] at hl hl' <;> try omega
  all_goals
    obtain rfl : A = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain rfl : B = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [List.nil_append, List.append_nil, DiagramPiece.whisker, List.map_cons,
      List.map_nil, List.cons.injEq, and_true] at h h'
    have e := congrArg List.length h.1
    have e' := congrArg List.length h.2
    simp at e e'
    have hlr : l = 0 ∧ r = 0 := by omega
    obtain ⟨rfl, rfl⟩ := hlr
    simp [FundamentalTangle.cross] at h h'
    try grind

/-- (Moves) Steps are closed under stacking above and below and under adding straight strands at
the sides.
Catalogue: qt-def-bottom-tangle. -/
theorem step_context {m : ℕ} {ls ls' : List (List (DiagramPiece m))}
    (h : DiagramPiece.Step ls ls') (C D : List (List (DiagramPiece m))) (a b : ℕ) :
    DiagramPiece.Step (C ++ DiagramPiece.whisker a b ls ++ D)
      (C ++ DiagramPiece.whisker a b ls' ++ D) := by
  obtain ⟨A, B, M, M', l, r, hM, rfl, rfl⟩ := h
  refine ⟨C ++ DiagramPiece.whisker a b A, DiagramPiece.whisker a b B ++ D, M, M', a + l, r + b,
    hM, ?_, ?_⟩ <;>
  · simp [DiagramPiece.whisker, List.map_append, List.append_assoc, Function.comp_def,
      -List.replicate_append_replicate]
    intro x _
    rw [← List.replicate_append_replicate, ← List.replicate_append_replicate, List.append_assoc]

/-- (Crossing) Two crossings `cross true` make the clasp `c₊`, whose components link as
`cPlus.linkingMatrix` says, and two `cross false` make `C₋`, with the opposite linking number.
Catalogue: qt-def-bottom-tangle. -/
theorem cross_clasps : cPlus.crossings = [cross true, cross true] ∧
    cMinus.crossings = [cross false, cross false] := by decide

/-- (Crossing) The sign of `cross ε` is the framing of the kink that it makes: `+1` for `true` and
`-1` for `false`.  A self crossing has the same sign for both directions of the strand.
Catalogue: qt-def-bottom-tangle. -/
theorem cross_kink_framing (ε : Bool) :
    ∃ D : BottomTangleDiagram 1, D.rows = [[.localMax], [.vertical, .localMax, .vertical],
        [.vertical, .vertical, cross ε], [.vertical, .localMin, .vertical]] ∧
      D.linkingMatrix 0 0 = if ε then 1 else -1 := by
  cases ε
  · exact ⟨{ rows := [[.localMax], [.vertical, .localMax, .vertical],
        [.vertical, .vertical, cross false], [.vertical, .localMin, .vertical]]
             widths := by decide
             ends := by decide
             covers := by decide }, rfl, by decide⟩
  · exact ⟨{ rows := [[.localMax], [.vertical, .localMax, .vertical],
        [.vertical, .vertical, cross true], [.vertical, .localMin, .vertical]]
             widths := by decide
             ends := by decide
             covers := by decide }, rfl, by decide⟩

/-- (Bottom tangle) Framed isotopy does not identify all one-component bottom tangles.
Catalogue: qt-def-bottom-tangle. -/
theorem nontrivial_bottomTangle_one : Nontrivial (BottomTangle 1) :=
  ⟨⟨_, _, curlTangle_ne_trivial⟩⟩

/-- (Bottom tangle) There is only one bottom tangle without components: diagrams of it have no
closed component, and straight rows can be removed.
Catalogue: qt-def-bottom-tangle. -/
theorem subsingleton_bottomTangle_zero : Subsingleton (BottomTangle 0) := by
  have hrows : ∀ D : BottomTangleDiagram 0, D.rows = List.replicate D.rows.length [] := by
    intro D
    have hc := D.covers
    simp only [List.ofFn_zero, List.sum_nil] at hc
    have hvert : ∀ r ∈ D.rows, ∀ t ∈ r, t = FundamentalTangle.vertical := by
      intro r hr t ht
      have h0 := List.sum_eq_zero_iff.mp hc.symm _
        (List.mem_map.mpr ⟨t, List.mem_flatten.mpr ⟨r, hr, ht⟩, rfl⟩)
      revert h0
      cases t <;> decide
    have chain : ∀ (L : List (List FundamentalTangle)) (w : ℕ),
        (∀ r ∈ L, ∀ t ∈ r, t = FundamentalTangle.vertical) →
        L.map (fun r => (r.map fun t => t.arity.1).sum) ++ [0] =
          w :: L.map (fun r => (r.map fun t => t.arity.2).sum) →
        w = 0 ∧ L = List.replicate L.length [] := by
      intro L
      induction L with
      | nil => intro w _ h; simp at h; exact ⟨h.symm, rfl⟩
      | cons r L ih =>
        intro w hv h
        rw [show r = List.replicate r.length .vertical from
          List.eq_replicate_of_mem (hv r List.mem_cons_self)] at h
        simp [FundamentalTangle.arity] at h
        obtain ⟨h1, h2⟩ := h
        obtain ⟨h3, h4⟩ := ih _ (fun s hs => hv s (List.mem_cons_of_mem _ hs)) h2
        refine ⟨by omega, ?_⟩
        rw [List.length_cons, List.replicate_succ, ← h4, List.eq_nil_of_length_eq_zero h3]
    exact (chain D.rows 0 hvert D.widths).2
  have key : ∀ (k : ℕ) (D : BottomTangleDiagram 0), D.rows.length = k →
      (Quot.mk _ D : BottomTangle 0) = Quot.mk _ emptyDiagram := by
    intro k
    induction k with
    | zero =>
      intro D hD
      obtain ⟨rows, _, _, _⟩ := D
      simp only [List.length_eq_zero_iff] at hD
      subst hD
      rfl
    | succ k ih =>
      intro D hD
      have hw : (List.replicate k ([] : List FundamentalTangle)).map
          (fun r => (r.map fun t => t.arity.1).sum) ++ [2 * 0] =
          0 :: (List.replicate k ([] : List FundamentalTangle)).map
            fun r => (r.map fun t => t.arity.2).sum := by
        simp [← List.replicate_succ, ← List.replicate_succ']
      let D' : BottomTangleDiagram 0 :=
        { rows := List.replicate k []
          widths := hw
          ends := fun i => i.elim0
          covers := by simp }
      refine Eq.trans ?_ (ih D' (List.length_replicate ..))
      refine (Quot.sound ⟨List.replicate k [], [], [], [[]], 0, 0,
        DiagramPiece.Move.unit 0, ?_, ?_⟩).symm
      · simp [D', DiagramPiece.whisker]
      · rw [hrows D, hD]
        simp [DiagramPiece.whisker, List.replicate_succ']
  refine ⟨fun T T' => ?_⟩
  induction T using Quot.ind with | mk D => ?_
  induction T' using Quot.ind with | mk D' => ?_
  rw [key _ D rfl, key _ D' rfl]

/-! ### Colourings in `ℤ/3`: the linking of two components -/

/-- A colour in `ℤ/3`. -/
abbrev Colour : Type := ZMod 3

/-- Colours side by side, the weights added. -/
def juxtapose (p q : List Colour × Colour) : List Colour × Colour := (p.1 ++ q.1, p.2 + q.2)

/-- The colourings below a piece for given colours above it, with weights: a strand keeps its
colour, the two ends of an arc have opposite colours, a crossing of `a` and `b` weighs `± ab`. -/
def pieceOut : FundamentalTangle → List Colour → Finset (List Colour × Colour)
  | .vertical, [a] => {([a], 0)}
  | .positive, [a, b] => {([b, a], a * b)}
  | .negative, [a, b] => {([b, a], -(a * b))}
  | .localMax, [] => Finset.univ.image fun a => ([a, -a], 0)
  | .localMin, [a, b] => if a + b = 0 then {([], 0)} else ∅
  | _, _ => ∅

/-- The colourings below a row. -/
def rowOut : List FundamentalTangle → List Colour → Finset (List Colour × Colour)
  | [], xs => if xs = [] then {([], 0)} else ∅
  | t :: ts, xs =>
    Finset.image₂ juxtapose (pieceOut t (xs.take t.arity.1)) (rowOut ts (xs.drop t.arity.1))

/-- The colourings below a list of rows. -/
def rowsOut : List (List FundamentalTangle) → List Colour → Finset (List Colour × Colour)
  | [], xs => {(xs, 0)}
  | r :: rs, xs =>
    (rowOut r xs).biUnion fun p => (rowsOut rs p.1).image fun q => (q.1, p.2 + q.2)

/-- The number of points above a row. -/
def ins (r : List FundamentalTangle) : ℕ := (r.map fun t => t.arity.1).sum

/-- The number of points below a row. -/
def outs (r : List FundamentalTangle) : ℕ := (r.map fun t => t.arity.2).sum

theorem juxtapose_assoc (a b c : List Colour × Colour) :
    juxtapose (juxtapose a b) c = juxtapose a (juxtapose b c) := by
  simp only [juxtapose, List.append_assoc, add_assoc]

theorem length_of_mem_pieceOut {t : FundamentalTangle} {xs : List Colour}
    {p : List Colour × Colour} (h : p ∈ pieceOut t xs) :
    xs.length = t.arity.1 ∧ p.1.length = t.arity.2 := by
  rcases t with _ | _ | _ | _ | _ <;> rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;>
    simp only [pieceOut, Finset.notMem_empty, Finset.mem_singleton, Finset.mem_image] at h <;>
    first
      | (subst h; exact ⟨rfl, rfl⟩)
      | (obtain ⟨a, -, rfl⟩ := h; exact ⟨rfl, rfl⟩)
      | (split_ifs at h with h' <;> simp only [Finset.notMem_empty, Finset.mem_singleton] at h;
         subst h; exact ⟨rfl, rfl⟩)

theorem length_of_mem_rowOut {r : List FundamentalTangle} :
    ∀ {xs : List Colour} {p : List Colour × Colour}, p ∈ rowOut r xs →
      xs.length = ins r ∧ p.1.length = outs r := by
  induction r with
  | nil =>
    intro xs p h
    unfold rowOut at h
    split_ifs at h with hx
    · rw [Finset.mem_singleton] at h; subst h hx; exact ⟨rfl, rfl⟩
    · simp at h
  | cons t ts ih =>
    intro xs p h
    rw [rowOut, Finset.mem_image₂] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨h1, h2⟩ := length_of_mem_pieceOut ha
    obtain ⟨h3, h4⟩ := ih hb
    simp only [juxtapose, List.length_append, ins, outs, List.map_cons, List.sum_cons] at *
    rw [List.length_take] at h1
    rw [List.length_drop] at h3
    omega

theorem rowOut_append {p q : List FundamentalTangle} :
    ∀ {x y : List Colour}, x.length = ins p →
      rowOut (p ++ q) (x ++ y) = Finset.image₂ juxtapose (rowOut p x) (rowOut q y) := by
  induction p with
  | nil =>
    intro x y hx
    obtain rfl : x = [] := List.eq_nil_of_length_eq_zero hx
    simp [rowOut, juxtapose]
  | cons t ts ih =>
    intro x y hx
    simp only [ins, List.map_cons, List.sum_cons] at hx
    have ht : (x.drop t.arity.1).length = ins ts := by rw [List.length_drop, ins]; omega
    rw [List.cons_append, rowOut, rowOut, List.take_append_of_le_length (by omega),
      List.drop_append_of_le_length (by omega), ih ht, Finset.image₂_assoc juxtapose_assoc]

theorem rowOut_replicate : ∀ (w : ℕ) {xs : List Colour}, xs.length = w →
    rowOut (List.replicate w .vertical) xs = {(xs, 0)}
  | 0, [], _ => rfl
  | w + 1, a :: xs, h => by
    have := rowOut_replicate w (xs := xs) (by simpa using h)
    simp [List.replicate_succ, rowOut, FundamentalTangle.arity, pieceOut, this, juxtapose]

theorem ins_replicate (w : ℕ) : ins (List.replicate w .vertical) = w := by
  simp [ins, FundamentalTangle.arity]

theorem rowsOut_append (A B : List (List FundamentalTangle)) :
    ∀ xs, rowsOut (A ++ B) xs =
      (rowsOut A xs).biUnion fun p => (rowsOut B p.1).image fun q => (q.1, p.2 + q.2) := by
  induction A with
  | nil => intro xs; simp [rowsOut]
  | cons r rs ih =>
    intro xs
    ext ⟨u, w⟩
    simp only [List.cons_append, rowsOut, ih, Finset.mem_biUnion, Finset.mem_image, Prod.exists,
      Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, hab, c, d, ⟨e, f, hef, g, h, hgh, rfl, rfl⟩, rfl, rfl⟩
      exact ⟨e, b + f, ⟨a, b, hab, e, f, hef, rfl, rfl⟩, _, _, hgh, rfl, (add_assoc _ _ _)⟩
    · rintro ⟨e, f, ⟨a, b, hab, e', f', hef, rfl, rfl⟩, g, h, hgh, rfl, rfl⟩
      exact ⟨a, b, hab, _, _, ⟨_, _, hef, _, _, hgh, rfl, rfl⟩, rfl, (add_assoc _ _ _).symm⟩

/-- Colours added on both sides. -/
def pad (a c : List Colour) (p : List Colour × Colour) : List Colour × Colour :=
  (a ++ p.1 ++ c, p.2)

theorem rowsOut_whisker {a c : List Colour} : ∀ (M : List (List FundamentalTangle))
    (b : List Colour),
    rowsOut (M.map fun row => List.replicate a.length .vertical ++ row ++
      List.replicate c.length .vertical) (a ++ b ++ c) = (rowsOut M b).image (pad a c) := by
  intro M
  induction M with
  | nil => intro b; simp [rowsOut, pad]
  | cons r rs ih =>
    intro b
    have hr : rowOut (List.replicate a.length .vertical ++ r ++
        List.replicate c.length .vertical) (a ++ b ++ c) = (rowOut r b).image (pad a c) := by
      by_cases hb : b.length = ins r
      · rw [List.append_assoc, List.append_assoc, rowOut_append (ins_replicate _).symm,
          rowOut_append hb, rowOut_replicate _ rfl, rowOut_replicate _ rfl]
        ext ⟨u, w⟩
        simp [juxtapose, pad]
      · have h0 : rowOut r b = ∅ := Finset.eq_empty_of_forall_notMem fun p hp =>
          hb (length_of_mem_rowOut hp).1
        rw [h0, Finset.image_empty]
        refine Finset.eq_empty_of_forall_notMem fun p hp => hb ?_
        have := (length_of_mem_rowOut hp).1
        simp [ins, FundamentalTangle.arity] at this ⊢
        omega
    rw [List.map_cons, rowsOut, hr, Finset.image_biUnion]
    rw [rowsOut, Finset.biUnion_image]
    refine Finset.biUnion_congr rfl fun p _ => ?_
    rw [show (pad a c p).1 = a ++ p.1 ++ c from rfl, ih, Finset.image_image, Finset.image_image]
    rfl

/-- A piece as a piece of a bottom tangle, a bead read as a strand. -/
def plainPiece {m : ℕ} : DiagramPiece m → FundamentalTangle := Sum.elim id fun _ => .vertical

theorem ins_append (p q : List FundamentalTangle) : ins (p ++ q) = ins p + ins q := by
  simp [ins]

theorem arity_plainPiece {m : ℕ} (t : DiagramPiece m) : (plainPiece t).arity = t.arity := by
  rcases t with t | b <;> rfl

theorem plainPiece_inl {m : ℕ} (t : FundamentalTangle) :
    plainPiece (Sum.inl t : DiagramPiece m) = t := rfl

theorem plainPiece_inr {m : ℕ} (b : Fin m × Bool) :
    plainPiece (Sum.inr b : DiagramPiece m) = .vertical := rfl

/-- Every move preserves the colourings. -/
theorem move_rowsOut {m : ℕ} {M M' : List (List (DiagramPiece m))} (h : DiagramPiece.Move M M') :
    ∃ r rs, M'.map (List.map plainPiece) = r :: rs ∧ ∀ b : List Colour, b.length = ins r →
      rowsOut (M.map (List.map plainPiece)) b = rowsOut (M'.map (List.map plainPiece)) b := by
  have fin : ∀ {M₀ : List (List FundamentalTangle)} {r : List FundamentalTangle} {rs},
      (∀ v : Fin (ins r) → Colour, rowsOut M₀ (List.ofFn v) = rowsOut (r :: rs) (List.ofFn v)) →
      ∀ b : List Colour, b.length = ins r → rowsOut M₀ b = rowsOut (r :: rs) b := by
    intro M₀ r rs hv b hb
    have : List.ofFn (fun i : Fin (ins r) => b.get (i.cast hb.symm)) = b := by
      apply List.ext_get (by simp [hb])
      intro i _ _; simp
    rw [← this]; exact hv _
  cases h
  case interchange p q =>
    refine ⟨_, _, rfl, fun b hb => ?_⟩
    simp only [List.map_cons, List.map_nil, List.map_append, List.map_replicate,
      plainPiece_inl] at hb ⊢
    set p' := p.map plainPiece with hp'
    set q' := q.map plainPiece with hq'
    have hi : (q.map fun t => t.arity.1).sum = ins q' := by
      simp [hq', ins, Function.comp_def, arity_plainPiece]
    have ho : (p.map fun t => t.arity.2).sum = outs p' := by
      simp [hp', outs, Function.comp_def, arity_plainPiece]
    rw [hi] at hb ⊢
    rw [ho]
    rw [ins_append, ins_replicate] at hb
    obtain ⟨x, y, rfl, hx⟩ : ∃ x y, b = x ++ y ∧ x.length = ins p' :=
      ⟨b.take (ins p'), b.drop (ins p'), (List.take_append_drop _ _).symm, by
        rw [List.length_take]; omega⟩
    have hy : y.length = ins q' := by rw [List.length_append] at hb; omega
    ext ⟨u, w⟩
    simp only [rowsOut, rowOut_append hx, rowOut_replicate _ hy, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_singleton, Finset.mem_image₂]
    constructor
    · rintro ⟨_, ⟨s, hs, t, ht, rfl⟩, _, rfl, heq⟩
      refine ⟨juxtapose s (y, 0), ⟨s, hs, _, rfl, rfl⟩, juxtapose (s.1, 0) t, ?_, ?_⟩
      · refine ⟨juxtapose (s.1, 0) t, ?_, _, rfl, by simp [juxtapose]⟩
        simp only [juxtapose]
        rw [rowOut_append (by rw [ins_replicate]; exact (length_of_mem_rowOut hs).2),
          rowOut_replicate _ (length_of_mem_rowOut hs).2]
        exact Finset.mem_image₂_of_mem (Finset.mem_singleton_self _) ht
      · simpa [juxtapose, add_assoc] using heq
    · rintro ⟨_, ⟨s, hs, _, rfl, rfl⟩, _, ⟨t', ht', _, rfl, rfl⟩, heq⟩
      simp only [juxtapose] at ht'
      rw [rowOut_append (by rw [ins_replicate]; exact (length_of_mem_rowOut hs).2),
        rowOut_replicate _ (length_of_mem_rowOut hs).2, Finset.mem_image₂] at ht'
      obtain ⟨_, he, t, ht, rfl⟩ := ht'
      rw [Finset.mem_singleton] at he
      subst he
      exact ⟨juxtapose s t, ⟨s, hs, t, ht, rfl⟩, _, rfl,
        by simpa [juxtapose, add_assoc] using heq⟩
  case interchange' p q =>
    refine ⟨_, _, rfl, fun b hb => ?_⟩
    simp only [List.map_cons, List.map_nil, List.map_append, List.map_replicate,
      plainPiece_inl] at hb ⊢
    set p' := p.map plainPiece with hp'
    set q' := q.map plainPiece with hq'
    have hi : (p.map fun t => t.arity.1).sum = ins p' := by
      simp [hp', ins, Function.comp_def, arity_plainPiece]
    have ho : (q.map fun t => t.arity.2).sum = outs q' := by
      simp [hq', outs, Function.comp_def, arity_plainPiece]
    rw [hi] at hb ⊢
    rw [ho]
    rw [ins_append, ins_replicate] at hb
    obtain ⟨x, y, rfl, hx⟩ : ∃ x y, b = x ++ y ∧ x.length = ins p' :=
      ⟨b.take (ins p'), b.drop (ins p'), (List.take_append_drop _ _).symm, by
        rw [List.length_take]; omega⟩
    ext ⟨u, w⟩
    simp only [rowsOut, rowOut_append hx, rowOut_append (hx.trans (ins_replicate _).symm),
      rowOut_replicate _ hx, Finset.mem_biUnion, Finset.mem_image, Finset.mem_singleton,
      Finset.mem_image₂]
    constructor
    · rintro ⟨_, ⟨s, hs, t, ht, rfl⟩, _, rfl, heq⟩
      refine ⟨juxtapose (x, 0) t, ⟨_, rfl, t, ht, rfl⟩, juxtapose s (t.1, 0), ?_, ?_⟩
      · refine ⟨juxtapose s (t.1, 0), ?_, _, rfl, by simp [juxtapose]⟩
        simp only [juxtapose]
        rw [rowOut_append hx, rowOut_replicate _ (length_of_mem_rowOut ht).2]
        exact Finset.mem_image₂_of_mem hs (Finset.mem_singleton_self _)
      · simpa [juxtapose, add_comm, add_left_comm] using heq
    · rintro ⟨_, ⟨_, rfl, t, ht, rfl⟩, _, ⟨s', hs', _, rfl, rfl⟩, heq⟩
      simp only [juxtapose] at hs'
      rw [rowOut_append hx, rowOut_replicate _ (length_of_mem_rowOut ht).2,
        Finset.mem_image₂] at hs'
      obtain ⟨s, hs, _, he, rfl⟩ := hs'
      rw [Finset.mem_singleton] at he
      subst he
      exact ⟨juxtapose s t, ⟨s, hs, t, ht, rfl⟩, _, rfl,
        by simpa [juxtapose, add_comm, add_left_comm] using heq⟩
  case unit w =>
    refine ⟨List.replicate w .vertical, [], by simp [plainPiece], fun b hb => ?_⟩
    rw [ins_replicate] at hb
    simp [plainPiece, rowsOut, rowOut_replicate _ hb]
  all_goals simp only [List.map_cons, List.map_nil, plainPiece_inl, plainPiece_inr]
  all_goals first | exact ⟨_, _, rfl, fun _ _ => trivial⟩ | refine ⟨_, _, rfl, fin ?_⟩
  all_goals first
    | decide +kernel
    | (rename_i ε; cases ε <;> decide +kernel)

/-- Each row takes as many points as there are above it. -/
def Chain : ℕ → List (List FundamentalTangle) → Prop
  | _, [] => True
  | k, r :: rs => ins r = k ∧ Chain (outs r) rs

theorem chain_of_widths : ∀ {rows : List (List FundamentalTangle)} {k e : ℕ},
    rows.map ins ++ [e] = k :: rows.map outs → Chain k rows
  | [], _, _, _ => trivial
  | r :: rs, k, e, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
    exact ⟨h.1, chain_of_widths h.2⟩

theorem chain_of_mem_rowsOut : ∀ {A B : List (List FundamentalTangle)} {xs : List Colour}
    {p : List Colour × Colour}, Chain xs.length (A ++ B) → p ∈ rowsOut A xs →
      Chain p.1.length B := by
  intro A
  induction A with
  | nil => intro B xs p h hp; rw [rowsOut, Finset.mem_singleton] at hp; subst hp; exact h
  | cons r rs ih =>
    intro B xs p h hp
    simp only [rowsOut, Finset.mem_biUnion, Finset.mem_image] at hp
    obtain ⟨s, hs, t, ht, rfl⟩ := hp
    refine ih (p := t) ?_ ht
    rw [(length_of_mem_rowOut hs).2]
    exact h.2

/-- The colourings of the ends of a bottom tangle diagram, with their weights. -/
def colourings {n : ℕ} (D : BottomTangleDiagram n) : Finset (List Colour × Colour) :=
  rowsOut D.rows []

/-- (Bottom tangle) A step of isotopy keeps the colourings. -/
theorem step_colourings {n : ℕ} {D D' : BottomTangleDiagram n} (h : D.Step D') :
    colourings D = colourings D' := by
  obtain ⟨A, B, M, M', l, r, hM, h1, h2⟩ := h
  have hmap : ∀ rows : List (List FundamentalTangle),
      (rows.map (List.map (Sum.inl (β := Fin n × Bool)))).map (List.map plainPiece) = rows := by
    intro rows; simp [Function.comp_def, plainPiece]
  have hw : ∀ M : List (List (DiagramPiece n)),
      (DiagramPiece.whisker l r M).map (List.map plainPiece) =
        (M.map (List.map plainPiece)).map fun row => List.replicate l .vertical ++ row ++
          List.replicate r .vertical := fun M => by
    simp [DiagramPiece.whisker, Function.comp_def, plainPiece]
  have e1 := congrArg (List.map (List.map plainPiece)) h1
  have e2 := congrArg (List.map (List.map plainPiece)) h2
  rw [hmap, List.map_append, List.map_append, hw] at e1 e2
  obtain ⟨r₀, rs, hM', hmove⟩ := move_rowsOut hM
  unfold colourings
  rw [e1, e2, List.append_assoc, List.append_assoc, rowsOut_append, rowsOut_append]
  refine Finset.biUnion_congr rfl fun p hp => congrArg (Finset.image _) ?_
  rw [rowsOut_append, rowsOut_append]
  refine congrArg (fun s => Finset.biUnion s _) ?_
  have hc : Chain 0 D'.rows := chain_of_widths D'.widths
  rw [e2, List.append_assoc] at hc
  have hp' := chain_of_mem_rowsOut (xs := []) hc hp
  rw [hM', List.map_cons, List.cons_append] at hp'
  have hlen : p.1.length = l + ins r₀ + r := by
    rw [← hp'.1, ins_append, ins_append, ins_replicate, ins_replicate]
  obtain ⟨a, b, c, habc, ha, hb, hc'⟩ : ∃ a b c, p.1 = a ++ b ++ c ∧ a.length = l ∧
      b.length = ins r₀ ∧ c.length = r :=
    ⟨p.1.take l, (p.1.drop l).take (ins r₀), (p.1.drop l).drop (ins r₀), by
      rw [List.append_assoc, List.take_append_drop, List.take_append_drop],
      by rw [List.length_take]; omega, by rw [List.length_take, List.length_drop]; omega,
      by rw [List.length_drop, List.length_drop]; omega⟩
  rw [habc, ← ha, ← hc', rowsOut_whisker, rowsOut_whisker, hmove b hb]

/-- Two arcs side by side. -/
def twoArcs : BottomTangleDiagram 2 where
  rows := [[.localMax, .localMax], [.vertical, .vertical, .vertical, .vertical]]
  widths := by decide
  ends := by decide
  covers := by decide

/-- The colourings of a bottom tangle. -/
def classColourings {n : ℕ} : BottomTangle n → Finset (List Colour × Colour) :=
  Quot.lift colourings fun _ _ h => step_colourings h

/-- (Bottom tangle) The clasp `c₊` is not isotopic to two unlinked arcs. -/
theorem cPlus_ne_twoArcs :
    (Quot.mk _ cPlus : BottomTangle 2) ≠ Quot.mk _ twoArcs :=
  fun h => absurd (congrArg classColourings h)
    (show colourings cPlus ≠ colourings twoArcs by decide +kernel)

/-- (Bottom tangle, negative clasp) The clasps `c₊` and `C₋` are not isotopic. -/
theorem cPlus_ne_cMinus : (Quot.mk _ cPlus : BottomTangle 2) ≠ Quot.mk _ cMinus :=
  fun h => absurd (congrArg classColourings h)
    (show colourings cPlus ≠ colourings cMinus by decide +kernel)

end BottomTangleHopfSanity

end
