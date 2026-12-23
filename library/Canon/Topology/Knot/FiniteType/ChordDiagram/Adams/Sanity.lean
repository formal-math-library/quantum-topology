import Canon.Topology.Knot.FiniteType.ChordDiagram.Adams

noncomputable section

open Set Real
open JacobiDiagram (HalfEdge)

local notation "𝕆" => TangleSkeleton.linesCircles 0 1
local notation "𝕎" => TangleSkeleton.withCircles (TangleSkeleton.twist 0) 1
local notation "𝟎" => Fin.mk 0 Nat.one_pos

namespace AdamsSanity

/-- The foot point of the circle of `𝕎`. -/
def loop : Fin (𝕎).circles ⊕ Fin (𝕎).arcs := .inl (Fin.mk 0 Nat.one_pos)

/-- The one-chord diagram `θ` on the circle. -/
def theta : JacobiDiagram 𝕎 Empty := (LinearChordDiagram.isolatedChords 1).toJacobiDiagram loop

lemma theta_ne_empty : theta ≠ JacobiDiagram.empty 𝕎 Empty := fun h => by
  have := congrArg JacobiDiagram.ends h
  simp only [theta, LinearChordDiagram.toJacobiDiagram, LinearChordDiagram.isolatedChords, mul_one,
    Order.lt_two_iff, JacobiDiagram.empty, Finset.image_eq_empty, Finset.range_eq_empty_iff,
    OfNat.ofNat_ne_zero] at this

/-- The diagram on the circle with half-edges `E` paired by `p`, when `p` is a fixed-point-free
involution of `E` keeping trivalent vertices whole (a check on the finite set `E`). -/
def ofFinitePair (E : Finset (HalfEdge 𝕎 Empty)) (p : HalfEdge 𝕎 Empty → HalfEdge 𝕎 Empty)
    (h : ∀ e ∈ E, p e ∈ E ∧ p (p e) = e ∧ p e ≠ e ∧
      ∀ k, (match e with | .inner v _ => HalfEdge.inner v k | e => e) ∈ E) :
    JacobiDiagram 𝕎 Empty where
  ends := E
  pair e := if e ∈ E then p e else e
  pair_pair e := by
    by_cases he : e ∈ E
    · simp only [if_pos he, if_pos (h e he).1, (h e he).2.1]
    · simp only [if_neg he]
  pair_eq_self e := by
    by_cases he : e ∈ E
    · rw [if_pos he]; exact iff_of_false (h e he).2.2.1 (not_not.2 he)
    · rw [if_neg he]; exact iff_of_true rfl he
  inner_mem v k k' hk := (h _ hk).2.2.2 k'

/-- The tripod: one trivalent vertex whose slot `k` is joined to the foot at position `k` on the
circle (three feet). -/
def tripod : JacobiDiagram 𝕎 Empty :=
  ofFinitePair {.inner 0 0, .inner 0 1, .inner 0 2, .foot loop 0, .foot loop 1, .foot loop 2}
    (fun
      | .foot j t => if h : t < 3 then .inner 0 ⟨t, h⟩ else .foot j t
      | .inner v k => if v = 0 then .foot loop k else .inner v k
      | e => e)
    (by decide)

/-- The tripod with the circle reversed: slot `k` joined to the foot at position `2 - k`. -/
def tripodRev : JacobiDiagram 𝕎 Empty :=
  ofFinitePair {.inner 0 0, .inner 0 1, .inner 0 2, .foot loop 0, .foot loop 1, .foot loop 2}
    (fun
      | .foot j t => if h : t < 3 then .inner 0 ⟨2 - t, by omega⟩ else .foot j t
      | .inner v k => if v = 0 then .foot loop (2 - k.val) else .inner v k
      | e => e)
    (by decide)

lemma tripod_bound : tripod.indexBound = 3 := by decide

/-- `transport R f D` is the basis vector of `D'` when `f` is injective on the half-edges of `D`
and carries them, with their pairing, onto those of `D'`. -/
lemma transport_eq_single (R : Type*) [CommRing R] {X X' : TangleSkeleton} {Y Y' : Type*}
    (f : HalfEdge X Y → HalfEdge X' Y') (D : JacobiDiagram X Y) (D' : JacobiDiagram X' Y')
    (hf : InjOn f D.ends) (hE : ∀ e, e ∈ D'.ends ↔ ∃ a ∈ D.ends, f a = e)
    (hp : ∀ a ∈ D.ends, D'.pair (f a) = f (D.pair a)) :
    JacobiDiagram.transport R f D = .single D' 1 := by
  have : Nonempty (HalfEdge X Y) := ⟨.inner 0 0⟩
  have key : ∀ e ∈ D'.ends, D'.pair e = f (D.pair (Function.invFunOn f D.ends e)) := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := (hE e).1 he
    rw [hf.leftInvOn_invFunOn ha, hp a ha]
  unfold JacobiDiagram.transport JacobiDiagram.ofPairing
  split_ifs with h
  · congr 1
    obtain ⟨hE', hp'⟩ := h.choose_spec
    have hends : h.choose.ends = D'.ends := by
      rw [hE']; ext e; simp only [Finset.mem_image, hE]
    refine JacobiDiagram.ext hends (funext fun e => ?_)
    by_cases he : e ∈ D'.ends
    · rw [key e he, hp' e (by rw [← hE', hends]; exact he)]
    · rw [(D'.pair_eq_self e).2 he, (h.choose.pair_eq_self e).2 (hends ▸ he)]
  · refine absurd ⟨D', ?_, fun e he => key e ?_⟩ h
    · ext e; simp only [Finset.mem_image, hE]
    · simpa only [Finset.mem_image, hE] using he

/-- `transport R f D` is the basis vector of `D` when `f` fixes every half-edge of `D`. -/
lemma transport_eq_single_self (R : Type*) [CommRing R] {X : TangleSkeleton} {Y : Type*}
    (f : HalfEdge X Y → HalfEdge X Y) (D : JacobiDiagram X Y) (hf : ∀ a ∈ D.ends, f a = a) :
    JacobiDiagram.transport R f D = .single D 1 := by
  have hpair : ∀ a ∈ D.ends, D.pair a ∈ D.ends := fun a ha => by
    by_contra h
    have := (D.pair_eq_self _).2 h
    rw [D.pair_pair] at this
    exact (D.pair_eq_self a).1 this.symm ha
  refine transport_eq_single R f D D (fun a ha b hb h => ?_) (fun e => ?_) fun a ha => ?_
  · rwa [hf a ha, hf b hb] at h
  · exact ⟨fun he => ⟨e, he, hf e he⟩, fun ⟨a, ha, h⟩ => h ▸ (hf a ha).symm ▸ ha⟩
  · rw [hf a ha, hf _ (hpair a ha)]

/-- The linear chord diagram of degree `n` with the partners `l` of `0, …, 2n - 1`. -/
def lcd (n : ℕ) (l : List ℕ) (h₁ : ∀ i < 2 * n, l.getD (l.getD i 0) 0 = i)
    (h₂ : ∀ i < 2 * n, l.getD i 0 < 2 * n ∧ l.getD i 0 ≠ i) : LinearChordDiagram where
  degree := n
  pair i := if i < 2 * n then l.getD i 0 else i
  pair_pair i := by
    by_cases hi : i < 2 * n
    · rw [if_pos hi, if_pos (h₂ i hi).1, h₁ i hi]
    · rw [if_neg hi, if_neg hi]
  pair_eq_self i := by
    by_cases hi : i < 2 * n
    · rw [if_pos hi]; exact ⟨fun h => absurd h (h₂ i hi).2, fun h => by omega⟩
    · rw [if_neg hi]; exact ⟨fun _ => by omega, fun _ => rfl⟩

/-- `12|34`. -/
def parallel : LinearChordDiagram := lcd 2 [1, 0, 3, 2] (by decide) (by decide)
/-- `13|24`. -/
def crossed : LinearChordDiagram := lcd 2 [2, 3, 0, 1] (by decide) (by decide)
/-- `14|23`. -/
def nested : LinearChordDiagram := lcd 2 [3, 2, 1, 0] (by decide) (by decide)
/-- `(0,4), (1,2), (3,5)`: a nesting with adjacent left ends only. -/
def leftNested : LinearChordDiagram := lcd 3 [4, 2, 1, 5, 0, 3] (by decide) (by decide)
/-- `(0,2), (1,5), (3,4)`: a nesting with adjacent right ends only. -/
def rightNested : LinearChordDiagram := lcd 3 [2, 5, 0, 4, 3, 1] (by decide) (by decide)

/-- The regular character of `ℤ/2`: `2` at the identity, `0` at the generator. -/
def regChar : Multiplicative (ZMod 2) → ℤ := fun g => if g = 1 then 2 else 0

end AdamsSanity

section AdamsTests

open AdamsSanity

/-- The counit of `A^fr` sends the empty diagram to `1` and kills the one-chord diagram.
Catalogue: qt-def-counit-of-the-hopf-algebra-of-chord-jacobi-diagrams. -/
theorem ChordDiagramAlgebra.counit_empty_theta :
    ChordDiagramAlgebra.counit ℤ (ChordDiagramAlgebra.mk ℤ .empty) = 1 ∧
      ChordDiagramAlgebra.counit ℤ (ChordDiagramAlgebra.mk ℤ (.isolatedChords 1)) = 0 := by
  simp only [ChordDiagramAlgebra.counit, ChordDiagramAlgebra.mk,
    RingQuot.liftAlgHom_mkAlgHom_apply]
  rw [LinearChordDiagram.liftMul_of, LinearChordDiagram.liftMul_of]
  exact ⟨if_pos rfl, if_neg Nat.one_ne_zero⟩

/-- The counit of `A^fr` kills every chord diagram of positive degree.
Catalogue: qt-def-counit-of-the-hopf-algebra-of-chord-jacobi-diagrams. -/
theorem ChordDiagramAlgebra.counit_mk_of_degree_ne_zero (R : Type*) [CommRing R]
    (D : LinearChordDiagram) (hD : D.degree ≠ 0) :
    ChordDiagramAlgebra.counit R (ChordDiagramAlgebra.mk R D) = 0 := by
  simp only [ChordDiagramAlgebra.counit, ChordDiagramAlgebra.mk,
    RingQuot.liftAlgHom_mkAlgHom_apply]
  rw [LinearChordDiagram.liftMul_of]
  exact if_neg hD

/-- The augmentation of any `A(X ∪ Y)` kills every nonempty Jacobi diagram.
Catalogue: qt-def-counit-of-the-hopf-algebra-of-chord-jacobi-diagrams. -/
theorem JacobiSpace.augmentation_of_ne_empty (R : Type*) [CommRing R] (X : TangleSkeleton)
    (Y : Type*) (D : JacobiDiagram X Y) (hD : D ≠ JacobiDiagram.empty X Y) :
    JacobiSpace.augmentation R X Y (Submodule.Quotient.mk (.single D 1)) = 0 := by
  simp only [JacobiSpace.augmentation, Submodule.liftQ_apply, Finsupp.lapply_apply]
  exact Finsupp.single_eq_of_ne' hD

/-- The augmentation of any `A(X ∪ Y)` (in particular `A(∅)`) is `1` on the empty diagram.
Catalogue: qt-def-the-augmentation-map. -/
theorem JacobiSpace.augmentation_empty (X : TangleSkeleton) (Y : Type*) :
    JacobiSpace.augmentation ℤ X Y (Submodule.Quotient.mk (.single (.empty X Y) 1)) = 1 := by
  simp only [JacobiSpace.augmentation, Submodule.liftQ_apply, Finsupp.lapply_apply,
    Finsupp.single_eq_same]

/-- The augmentation of `A(○)` kills the one-chord diagram `θ`.
Catalogue: qt-def-the-augmentation-map. -/
theorem JacobiSpace.augmentation_theta :
    JacobiSpace.augmentation ℤ 𝕎 Empty (Submodule.Quotient.mk (.single theta 1)) = 0 := by
  simp only [JacobiSpace.augmentation, Submodule.liftQ_apply, Finsupp.lapply_apply]
  exact Finsupp.single_eq_of_ne' theta_ne_empty

/-- `K^{⊗1}` is `K`: its one component is `K` with the framing of `K`.
Catalogue: qt-def-disconnected-q-fold-cabling-of-a-framed-knot. -/
theorem FramedTangle.IsDisconnectedKnotCabling.one {K : FramedTangle 𝕆}
    {L : FramedTangle (TangleSkeleton.withCircles 𝕆 1)} (h : K.IsDisconnectedKnotCabling 1 L) :
    L.circ (Fin.mk 0 Nat.one_pos) = K.circ 𝟎 ∧
      L.circFrame (Fin.mk 0 Nat.one_pos) = K.circFrame 𝟎 := by
  obtain ⟨-, -, -, -, -, -, ε, -, -, -, e, he⟩ := h
  rcases hei : e (Fin.mk 0 Nat.one_pos) with ⟨j, hj⟩ | k
  · exact (hj (Fin.ext (Nat.lt_one_iff.1 j.2))).elim
  · obtain ⟨hf, hc⟩ := (he _).2 k hei
    refine ⟨funext fun z => (hc z).trans ?_, hf⟩
    simp only [Fin.val_eq_zero, CharP.cast_eq_zero, zero_mul, zero_div, zero_smul, add_zero]

/-- Every component of `K^{⊗q}` carries the framing of `K`.
Catalogue: qt-def-disconnected-q-fold-cabling-of-a-framed-knot. -/
theorem FramedTangle.IsDisconnectedKnotCabling.circFrame_eq {K : FramedTangle 𝕆} {q : ℕ}
    {L : FramedTangle (TangleSkeleton.withCircles 𝕆 q)} (h : K.IsDisconnectedKnotCabling q L)
    (i : Fin (TangleSkeleton.withCircles 𝕆 q).circles) : L.circFrame i = K.circFrame 𝟎 := by
  obtain ⟨-, -, -, -, -, -, ε, -, -, -, e, he⟩ := h
  rcases hei : e i with ⟨j, hj⟩ | k
  · exact (hj (Fin.ext (Nat.lt_one_iff.1 j.2))).elim
  · exact ((he i).2 k hei).1

/-- `ψ^0(K)` is not defined: no framed knot is a `0`-th connected cabling.
Catalogue: qt-def-connected-cabling-adams-operation-of-a-framed-knot. -/
theorem FramedTangle.not_isAdamsCabling_zero (K K' : FramedTangle 𝕆) : ¬ K.IsAdamsCabling 0 K' :=
  fun h => h.1 rfl

/-- At the base point `ψ^q(K)` is `K(1)` pushed by `ε` along the framing, and framed like `K(1)`.
Catalogue: qt-def-connected-cabling-adams-operation-of-a-framed-knot. -/
theorem FramedTangle.IsAdamsCabling.basepoint {K K' : FramedTangle 𝕆} {q : ℤ}
    (h : K.IsAdamsCabling q K') : ∃ ε : ℝ, 0 < ε ∧ K'.circ 𝟎 1 = K.circ 𝟎 1 + ε • K.circFrame 𝟎 1 ∧
      K'.circFrame 𝟎 1 = K.circFrame 𝟎 1 := by
  obtain ⟨-, -, -, ε, hε, w, -, -, -, hs⟩ := h
  obtain ⟨hf, hc⟩ := hs 0
  simp only [mul_zero, Circle.exp_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul,
    add_zero] at hf hc
  exact ⟨ε, hε, hc, hf⟩

/-- `ψ^1(K)` is `K` with the framing of `K` at every point, pushed off by
`ε (cos s ν + sin s w)`: the family that tends to `K` as `ε → 0`.
Catalogue: qt-def-connected-cabling-adams-operation-of-a-framed-knot. -/
theorem FramedTangle.IsAdamsCabling.one {K K' : FramedTangle 𝕆} (h : K.IsAdamsCabling 1 K') :
    K'.circFrame 𝟎 = K.circFrame 𝟎 ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ w : Circle → EuclideanSpace ℝ (Fin 3),
      ∀ s : ℝ, K'.circ 𝟎 (Circle.exp s) - K.circ 𝟎 (Circle.exp s) =
        ε • (cos s • K.circFrame 𝟎 (Circle.exp s) + sin s • w (Circle.exp s)) := by
  obtain ⟨-, -, -, ε, hε, w, -, -, -, hs⟩ := h
  refine ⟨funext fun z => ?_, ε, hε, w, fun s => ?_⟩
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    simpa only [Int.cast_one, one_mul] using (hs s).1
  · rw [(hs s).2]
    simp only [Int.cast_one, one_mul, add_sub_cancel_left]

/-- `ψ^0` fixes the empty diagram.
Catalogue: qt-def-adams-operation-on-the-hopf-algebra-of-chord-jacobi-diagrams. -/
theorem JacobiDiagram.adamsOperation_zero_empty :
    JacobiDiagram.adamsOperation ℤ 0 (.single (.empty 𝕎 Empty) 1) = .single (.empty 𝕎 Empty) 1 := by
  simp only [JacobiDiagram.adamsOperation, ↓reduceDIte, LinearMap.coe_comp, Function.comp_apply,
    Finsupp.lapply_apply, Finsupp.single_eq_same, Finsupp.lsingle_apply]

/-- `ψ^0` kills the one-chord diagram.
Catalogue: qt-def-adams-operation-on-the-hopf-algebra-of-chord-jacobi-diagrams. -/
theorem JacobiDiagram.adamsOperation_zero_theta :
    JacobiDiagram.adamsOperation ℤ 0 (.single AdamsSanity.theta 1) = 0 := by
  rw [JacobiDiagram.adamsOperation, dif_pos rfl, LinearMap.comp_apply, Finsupp.lapply_apply,
    Finsupp.single_eq_of_ne' AdamsSanity.theta_ne_empty, map_zero]

/-- `ψ^1` is the identity: the one-sheeted cover has the one lift `D` of every diagram `D`.
Catalogue: qt-def-adams-operation-on-the-hopf-algebra-of-chord-jacobi-diagrams. -/
theorem JacobiDiagram.adamsOperation_one (R : Type*) [CommRing R] :
    JacobiDiagram.adamsOperation R 1 = LinearMap.id := by
  refine Finsupp.lhom_ext fun D r => ?_
  simp only [JacobiDiagram.adamsOperation, dif_neg one_ne_zero, if_pos one_pos, LinearMap.id_comp,
    LinearMap.id_apply]
  rw [SkeletonCover.pullback, Finsupp.linearCombination_single]
  have hsh : ∀ x hn j, (SkeletonCover.connected 𝕎 x (Int.natAbs 1) hn).sheets j = 1 :=
    fun x hn j => by simp only [SkeletonCover.connected, Int.natAbs_one, ite_self]
  have hsup : ∀ x hn, Finset.univ.sup (SkeletonCover.connected 𝕎 x (Int.natAbs 1) hn).sheets = 1 :=
    fun x hn => by
      rw [show (SkeletonCover.connected 𝕎 x (Int.natAbs 1) hn).sheets = fun _ => 1 from
        funext (hsh x hn), Finset.sup_const ⟨AdamsSanity.loop, Finset.mem_univ _⟩]
  dsimp only
  rw [Finset.sum_eq_single_of_mem (fun (e : HalfEdge 𝕎 Empty) _ => match e with
      | .foot j _ => (j, 0)
      | _ => (AdamsSanity.loop, 0)) ?mem ?other]
  · rw [transport_eq_single_self R _ D fun a ha => ?_, Finsupp.smul_single, smul_eq_mul, mul_one]
    rcases a with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
    · rfl
    · exact y.elim
    · dsimp only
      split_ifs with h
      · simp only [zero_mul, zero_add]
      · classical
        exact absurd (Finset.mem_filter.2 ⟨ha, j, t, rfl⟩) h
  · let _ : DecidableEq Empty := fun a b => Classical.propDecidable (a = b)
    classical
    refine Finset.mem_pi.2 fun e he => ?_
    obtain ⟨j, t, rfl⟩ := (Finset.mem_filter.1 he).2
    dsimp only
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, ?_⟩, rfl, ?_⟩
    · rw [hsup, Finset.mem_range]
      exact Nat.one_pos
    · rw [hsh]
      exact Nat.one_pos
  · let _ : DecidableEq Empty := fun a b => Classical.propDecidable (a = b)
    classical
    intro l hl hne
    refine absurd (funext₂ fun e he => ?_) hne
    obtain ⟨j, t, rfl⟩ := (Finset.mem_filter.1 he).2
    have := Finset.mem_pi.1 hl _ he
    dsimp only at this ⊢
    obtain ⟨-, hb, hs⟩ := Finset.mem_filter.1 this
    rw [hsh] at hs
    exact Prod.ext hb (Nat.lt_one_iff.1 hs)

/-- `ψ^{-1}` carries the sign `(-1)^{#feet}`: the reversed tripod (three feet) has total
coefficient `-1`, not `1`.
Catalogue: qt-def-adams-operation-on-the-hopf-algebra-of-chord-jacobi-diagrams. -/
theorem JacobiDiagram.reverseLoop_tripod_sum :
    (JacobiDiagram.reverseLoop ℤ AdamsSanity.tripod).sum (fun _ c => c) = -1 := by
  have hcard : (AdamsSanity.tripod.ends.filter fun e => e.isInner = false).card = 3 := by decide
  rw [JacobiDiagram.reverseLoop,
    transport_eq_single ℤ _ AdamsSanity.tripod AdamsSanity.tripodRev ?_ ?_ ?_, hcard,
    Finsupp.smul_single, Finsupp.sum_single_index rfl]
  · norm_num
  · intro a ha b hb
    rw [AdamsSanity.tripod_bound]
    revert a b
    decide
  · intro e
    rw [AdamsSanity.tripod_bound, ← Finset.mem_image]
    revert e
    rw [← Finset.ext_iff]
    decide
  · rw [AdamsSanity.tripod_bound]
    decide

/-- `ψ^2` of the regular character of `ℤ/2` at the generator is `χ(1) = 2`, not `χ(σ)² = 0`.
Catalogue: qt-def-adams-operation. -/
theorem Representation.adamsOperation_two_regChar :
    Representation.adamsOperation ℤ 2 regChar (Multiplicative.ofAdd 1) = 2 := by
  simp only [Representation.adamsOperation, LinearMap.funLeft_apply, regChar]
  decide

/-- `ψ^0 χ` is the constant function `χ(1)` (the dimension, for a character).
Catalogue: qt-def-adams-operation. -/
theorem Representation.adamsOperation_zero {k G : Type*} [CommSemiring k] [Monoid G] (χ : G → k) :
    Representation.adamsOperation k 0 χ = fun _ => χ 1 := by
  funext g
  simp only [Representation.adamsOperation, LinearMap.funLeft_apply, pow_zero]

/-- `12|34` and `13|24` are regular; `14|23` is not.
Catalogue: qt-def-xi-d-the-number-of-regular-linearized-chord-diagrams. -/
theorem LinearChordDiagram.isRegular_degree_two :
    parallel.IsRegular ∧ crossed.IsRegular ∧ ¬ nested.IsRegular := by
  unfold LinearChordDiagram.IsRegular parallel crossed nested
  decide

/-- A nesting with adjacent left ends only, and one with adjacent right ends only, are not regular.
Catalogue: qt-def-xi-d-the-number-of-regular-linearized-chord-diagrams. -/
theorem LinearChordDiagram.not_isRegular_left_right :
    ¬ leftNested.IsRegular ∧ ¬ rightNested.IsRegular := by
  unfold LinearChordDiagram.IsRegular leftNested rightNested
  decide

/-- `ξ₀ = 1`: the empty diagram is the one regular diagram of degree `0`.
Catalogue: qt-def-xi-d-the-number-of-regular-linearized-chord-diagrams. -/
theorem LinearChordDiagram.regularCount_zero : LinearChordDiagram.regularCount 0 = 1 := by
  rw [LinearChordDiagram.regularCount, Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨⟨.empty, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩⟩⟩
  rintro ⟨D, hD, -⟩ ⟨E, hE, -⟩
  refine Subtype.ext (LinearChordDiagram.ext (hD.trans hE.symm) (funext fun i => ?_))
  rw [(D.pair_eq_self i).2 (by omega), (E.pair_eq_self i).2 (by omega)]

/-- `ξ₂ = 2` (the Fishburn number): of `12|34`, `13|24`, `14|23` only the first two are regular.
Catalogue: qt-def-xi-d-the-number-of-regular-linearized-chord-diagrams. -/
theorem LinearChordDiagram.regularCount_two : LinearChordDiagram.regularCount 2 = 2 := by
  have hreg := LinearChordDiagram.isRegular_degree_two
  rw [LinearChordDiagram.regularCount, Nat.card_eq_two_iff]
  refine ⟨⟨parallel, rfl, hreg.1⟩, ⟨crossed, rfl, hreg.2.1⟩,
    fun h => (show parallel.pair 0 ≠ crossed.pair 0 by decide) (congrArg (fun D => D.1.pair 0) h),
    Set.eq_univ_of_forall fun ⟨D, hD, hr⟩ => ?_⟩
  have hlt : ∀ i < 4, D.pair i < 4 := fun i hi => by
    by_contra h
    have h1 := (D.pair_eq_self (D.pair i)).2 (by omega)
    rw [D.pair_pair] at h1
    have := (D.pair_eq_self i).1 h1.symm
    omega
  have hne : ∀ i < 4, D.pair i ≠ i := fun i hi h => by
    have := (D.pair_eq_self i).1 h
    omega
  have key : ∀ i j, D.pair i = j → D.pair j = i := fun i j h => by rw [← h]; exact D.pair_pair i
  have hext : ∀ E : LinearChordDiagram, E.degree = 2 → (∀ i < 4, D.pair i = E.pair i) → D = E :=
    fun E hE h => LinearChordDiagram.ext (hD.trans hE.symm) (funext fun i => by
      rcases lt_or_ge i 4 with hi | hi
      · exact h i hi
      · rw [(D.pair_eq_self i).2 (by omega), (E.pair_eq_self i).2 (by omega)])
  have a0 := hlt 0 (by omega); have b0 := hne 0 (by omega)
  have a1 := hlt 1 (by omega); have b1 := hne 1 (by omega)
  have a2 := hlt 2 (by omega); have b2 := hne 2 (by omega)
  have a3 := hlt 3 (by omega); have b3 := hne 3 (by omega)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.mk.injEq]
  rcases (by omega : D.pair 0 = 1 ∨ D.pair 0 = 2 ∨ D.pair 0 = 3) with h0 | h0 | h0
  · have h1 := key _ _ h0
    have h2 : D.pair 2 = 3 := by
      have c : D.pair 2 ≠ 0 := fun h => by have := key _ _ h; omega
      have d : D.pair 2 ≠ 1 := fun h => by have := key _ _ h; omega
      omega
    have h3 := key _ _ h2
    left
    refine hext _ rfl fun i hi => ?_
    interval_cases i <;> simp only [h0, h1, h2, h3] <;> rfl
  · have h2 := key _ _ h0
    have h1 : D.pair 1 = 3 := by
      have c : D.pair 1 ≠ 0 := fun h => by have := key _ _ h; omega
      have d : D.pair 1 ≠ 2 := fun h => by have := key _ _ h; omega
      omega
    have h3 := key _ _ h1
    right
    refine hext _ rfl fun i hi => ?_
    interval_cases i <;> simp only [h0, h1, h2, h3] <;> rfl
  · have h3 := key _ _ h0
    have h1 : D.pair 1 = 2 := by
      have c : D.pair 1 ≠ 0 := fun h => by have := key _ _ h; omega
      have d : D.pair 1 ≠ 3 := fun h => by have := key _ _ h; omega
      omega
    have := (hr 0 (by omega)).1
    simp only [zero_add] at this
    exact (this ⟨by omega, by omega⟩).elim

end AdamsTests
