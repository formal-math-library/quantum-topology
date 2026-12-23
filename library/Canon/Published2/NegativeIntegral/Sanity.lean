import Canon.FiniteTypeFoundations.JacobiCategory.DiagramAlgebra
import Canon.Jacobi.GaussianIntegral
import Canon.Lemmas.Links2.NegativeIntegral.Circles
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Matchings
import Canon.Lemmas.StatementNotions.AxelrodSinger.GraphCounting
import Canon.Published2.NegativeIntegral

/-!
# Tests of the formal integral in negative dimension
-/

namespace Published2.NegativeIntegral.Sanity

open Jacobi FiniteTypeFoundations

variable {L X : Type}

theorem isBalanced_iff [Fintype L] [DecidableEq X] (m : ℕ) (col : L → X) :
    IsBalanced m col ↔ ∀ x, Fintype.card {l // col l = x} = 2 * m := by
  refine forall_congr' fun x => ?_
  rw [← Nat.card_eq_fintype_card, ← Nat.cast_inj (R := ℕ∞)]
  exact iff_of_eq (congrArg₂ _ (Set.toFinite _).cast_ncard_eq.symm (by simp))

/-- Two legs of one colour are balanced for the dimension `-2`, and no other number of legs is. -/
theorem isBalanced_one_iff (n : ℕ) : IsBalanced 1 (fun _ : Fin n => ()) ↔ n = 2 := by
  rw [isBalanced_iff]
  simp

/-- A pairing of the legs of each colour is a family of pairings, one for each colour. -/
def legPairingEquiv (col : L → X) :
    LegPairing col ≃ ∀ x, LegPairing fun _ : {l // col l = x} => () where
  toFun φ x := ⟨φ.1.subtypeEquiv fun l => by rw [(φ.2 l).2.2], fun l =>
    ⟨Subtype.ext (φ.2 l.1).1, fun h => (φ.2 l.1).2.1 (congrArg Subtype.val h), rfl⟩⟩
  invFun ψ := ⟨(Equiv.sigmaFiberEquiv col).permCongr (Equiv.sigmaCongrRight fun x => (ψ x).1),
    fun l => by
      have key : ∀ x (y : {l // col l = x}), (Equiv.sigmaFiberEquiv col).permCongr
          (Equiv.sigmaCongrRight fun x => (ψ x).1) y.1 = (ψ x).1 y := by
        rintro _ ⟨y, rfl⟩
        rfl
      obtain ⟨h, h', -⟩ := (ψ (col l)).2 ⟨l, rfl⟩
      rw [key _ ⟨l, rfl⟩, key]
      exact ⟨congrArg Subtype.val h, fun e => h' (Subtype.ext e), ((ψ (col l)).1 ⟨l, rfl⟩).2⟩⟩
  left_inv φ := Subtype.ext (Equiv.ext fun l => rfl)
  right_inv ψ := by
    funext x
    refine Subtype.ext (Equiv.ext fun l => Subtype.ext ?_)
    obtain ⟨l, rfl⟩ := l
    rfl

/-- For `2 m` legs of each colour there are `(2 m - 1)‼ ^ |X|` ways of pairing up the legs of each
colour. -/
theorem card_legPairing [Finite L] [Fintype X] {m : ℕ} {col : L → X} (h : IsBalanced m col) :
    Nat.card (LegPairing col) = Nat.doubleFactorial (2 * m - 1) ^ Fintype.card X := by
  classical
  have := Fintype.ofFinite L
  rw [Nat.card_congr (legPairingEquiv col), Nat.card_pi, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [← Skein.RelKauffmanCylinder.card_matchings, ← Nat.card_eq_fintype_card]
  have e := Fintype.equivFinOfCardEq ((isBalanced_iff m col).1 h x)
  refine Nat.card_congr (e.permCongr.subtypeEquiv fun g => ?_)
  rw [Equiv.ext_iff, ← e.forall_congr_right, ← e.forall_congr_right, ← forall_and]
  simp [Equiv.permCongr_apply]

/-- The sum over the pairings, listed by `e`, for a graph. -/
theorem gluePairs_cls {k : Type*} [CommRing k] {V ι : Type} [Fintype V] [DecidableEq V] [Fintype L]
    [DecidableEq L] (δ : k) (G : Diagram V L) {col : L → X} [Fintype ι] (e : ι ≃ LegPairing col) :
    gluePairs δ col (G.cls k) =
      ∑ i, Space.relabelLegs k (Equiv.equivOfIsEmpty {l // (e i).1 l = l} Empty)
      (Space.contract k δ (e i).1 (fun l => ((e i).2 l).1) (G.cls k)) := by
  rw [gluePairs, LinearMap.sum_apply]
  exact (@Fintype.sum_equiv _ _ _ _ (_) _ e _ _ fun i => rfl).symm

/-- The sum over the pairings for a graph without trivalent vertices: every pairing gives a union of
circles, and `s` lists their numbers. -/
theorem gluePairs_of_isEmpty {k : Type*} [CommRing k] {V ι : Type} [Fintype V] [DecidableEq V]
    [IsEmpty V] [Fintype L] [DecidableEq L] (δ : k) (G : Diagram V L) {col : L → X} [Fintype ι]
    (e : ι ≃ LegPairing col) {s : Multiset ℕ}
    (h : (Finset.univ.val.map fun i => G.glueLoops (e i).1) = s) :
    gluePairs δ col (G.cls k) = (s.map (δ ^ ·)).sum • 1 := by
  rw [← h, Multiset.map_map, gluePairs_cls δ G e]
  refine Eq.trans ?_
    (Finset.sum_smul (s := Finset.univ) (f := fun i => δ ^ G.glueLoops (e i).1)).symm
  exact Finset.sum_congr rfl fun i _ => contract_of_isEmpty _ _ _ _ _

/-- The value on a graph with `2 m` legs of each colour. -/
theorem value_of {k : Type*} [CommRing k] {V : Type} [Fintype V] [Fintype L] [DecidableEq L] {m : ℕ}
    (G : Diagram V L) {col : L → X} (h : IsBalanced m col) :
    value k X m (DiagramSpace.of k G col) = gluePairs (-2 * m : k) col (G.cls k) := by
  rw [value, DiagramSpace.lift_of, if_pos h]

/-- The value on a graph with another number of legs of some colour is zero. -/
theorem value_of_not_isBalanced {k : Type*} [CommRing k] {V : Type} [Fintype V] [Fintype L]
    {m : ℕ} (G : Diagram V L) {col : L → X} (h : ¬ IsBalanced m col) :
    value k X m (DiagramSpace.of k G col) = 0 := by
  classical
  rw [value, DiagramSpace.lift_of, if_neg h, LinearMap.zero_apply]

/-- The integral of one strut in dimension `-2` is a circle, `-2`. -/
theorem value_strut (k : Type*) [CommRing k] :
    value k Unit 1 (DiagramSpace.strut k () ()) = (-2 : k) • 1 := by
  rw [show DiagramSpace.strut k () () = DiagramSpace.of k strutGraph fun _ => () from rfl,
    value_of _ ((isBalanced_iff 1 _).2 (by decide)),
    gluePairs_of_isEmpty (s := {1}) _ _ (Equiv.refl _) (by decide)]
  simp

/-- The colours of the legs of four struts that join the colours `0` and `1`. -/
def fourColours : (Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2) → Fin 2 :=
  Sum.elim (Sum.elim ![0, 1] ![0, 1]) (Sum.elim ![0, 1] ![0, 1])

/-- The first term of the source's computed example: in dimension `-4` the integral of
`(x — y)⁴ / 24` is `(16 - 4 - 4 - 4 + 16 - 4 - 4 - 4 + 16) / 24 = 1`, a sum over nine pairings. -/
theorem value_strut_pow (k : Type*) [CommRing k] :
    value k (Fin 2) 2 (DiagramSpace.strut k 0 1 ^ 4) = (24 : k) • 1 := by
  have h : (Finset.univ.val.map fun ψ : ∀ x, LegPairing fun _ : {l // fourColours l = x} => () =>
      ((strutGraph.sum strutGraph).sum (strutGraph.sum strutGraph)).glueLoops
        ((legPairingEquiv fourColours).symm ψ).1) = {1, 1, 1, 1, 1, 1, 2, 2, 2} := by decide +kernel
  have hs : DiagramSpace.strut k 0 1 ^ 4 = DiagramSpace.of k
      ((strutGraph.sum strutGraph).sum (strutGraph.sum strutGraph)) fourColours := by
    rw [show DiagramSpace.strut k (0 : Fin 2) 1 = DiagramSpace.of k strutGraph ![0, 1] from rfl]
    rw [pow_succ, pow_succ, pow_two, mul_assoc, DiagramSpace.of_mul_of, DiagramSpace.of_mul_of]
    rfl
  rw [hs, value_of _ ((isBalanced_iff 2 fourColours).2 (by decide)),
    gluePairs_of_isEmpty _ _ (legPairingEquiv fourColours).symm h]
  congr 1
  norm_num

/-- In dimension `-2` the sum over the three pairings of four legs is a combination of non-empty
graphs: two struts give `4 - 2 - 2 = 0` circles. -/
theorem aug_of_mem_pairingRelation {k : Type*} [CommRing k] {x : Space k Empty}
    (hx : x ∈ pairingRelation k 1) : LMO.aug k x = 0 := by
  obtain ⟨y, rfl⟩ := hx
  refine LinearMap.congr_fun (f := (LMO.aug k).comp (gluePairs _ _)) (g := 0)
    (Space.hom_ext fun n D => ?_) y
  rw [LinearMap.comp_apply, LinearMap.zero_apply, ← Diagram.cls_fin]
  rcases n with - | n
  · obtain ⟨f, hf, hf', rfl⟩ := exists_eq_chords D
    have h : ∀ (f : Fin 4 → Fin 4) (hf : ∀ i, f (f i) = i) (hf' : ∀ i, f i ≠ i),
        (Finset.univ.val.map fun φ : LegPairing fun _ : Fin 4 => () =>
          (LMO.chords f hf hf').glueLoops φ.1) = {1, 1, 2} := by decide +kernel
    rw [gluePairs_of_isEmpty _ _ (Equiv.refl _) (h f hf hf'), map_smul]
    simp
    norm_num
  · rw [gluePairs, LinearMap.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun φ _ => ?_
    rw [LinearMap.comp_apply, Space.contract_cls, map_smul, map_smul, Space.relabelLegs_cls,
      aug_cls_of_nonempty, smul_zero]

/-- The integral is not zero: in dimension `-2` the value `-2` of a strut survives the relation
`P_2`. -/
theorem integral_strut_ne_zero : integral ℚ Unit 1 (DiagramSpace.strut ℚ () ()) ≠ 0 := fun h => by
  have h' := aug_of_mem_pairingRelation ((Submodule.Quotient.mk_eq_zero _).1 h)
  rw [value_strut, map_smul, LMO.aug_one] at h'
  norm_num at h'

/-- In dimension `0` the relation is `P_1`, which sets the theta graph to zero: it arises from a
graph with two legs, the theta graph with an edge cut open. -/
theorem theta_mem_pairingRelation (k : Type*) [CommRing k] :
    Diagram.theta.cls k ∈ pairingRelation k 0 := by
  refine ⟨openTheta.cls k, ?_⟩
  let u : LegPairing fun _ : Fin 2 => () := ⟨Equiv.swap 0 1, by decide⟩
  have h : ∀ φ, φ = u := by decide
  let e : Unit ≃ LegPairing fun _ : Fin 2 => () :=
    ⟨fun _ => u, fun _ => (), fun _ => rfl, fun φ => (h φ).symm⟩
  refine (gluePairs_cls _ openTheta e).trans ?_
  rw [Fintype.sum_unique]
  exact contract_openTheta _ _ _ (fun l => ((e ()).2 l).2.1) _

/-- The pairing of the legs that glues them to the ends of `K` struts. -/
def strutPairs {K : ℕ} (e : Fin K × Bool ≃ L) : Equiv.Perm L :=
  e.permCongr (Function.Involutive.toPerm flipEnds flipEnds_flipEnds)

theorem strutPairs_apply {K : ℕ} (e : Fin K × Bool ≃ L) (i : Fin K × Bool) :
    strutPairs e (e i) = e (flipEnds i) := by
  simp only [strutPairs, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

theorem strutPairs_involutive {K : ℕ} (e : Fin K × Bool ≃ L) (l : L) :
    strutPairs e (strutPairs e l) = l ∧ strutPairs e l ≠ l := by
  obtain ⟨i, rfl⟩ := e.surjective l
  rw [strutPairs_apply, strutPairs_apply, flipEnds_flipEnds]
  exact ⟨rfl, fun h => (isEmpty_fixed_flipEnds _).false ⟨i, e.injective h⟩⟩

/-- The ends of `K` struts can be glued to `2 K` legs in `2 ^ K K!` ways that give one pairing. -/
theorem card_strutPairs [Fintype L] [DecidableEq L] {φ : Equiv.Perm L}
    (hφ : ∀ l, φ (φ l) = l ∧ φ l ≠ l) :
    Nat.card {e : Fin (Fintype.card L / 2) × Bool ≃ L // strutPairs e = φ} =
      2 ^ (Fintype.card L / 2) * (Fintype.card L / 2).factorial := by
  have h2 : 2 ∣ Fintype.card L := by
    have hs : φ.support = Finset.univ :=
      Finset.eq_univ_of_forall fun l => Equiv.Perm.mem_support.2 (hφ l).2
    rw [← Finset.card_univ, ← hs]
    exact Equiv.Perm.two_dvd_card_support (Equiv.ext fun l => by rw [pow_two]; exact (hφ l).1)
  rw [← StatementNotions.AxelrodSinger.card_equiv_pairing (α := Fin (Fintype.card L / 2) × Bool)
    (s := Function.Involutive.toPerm flipEnds flipEnds_flipEnds) (f := φ) ?_ hφ ?_ ?_]
  · refine Nat.card_congr (Equiv.subtypeEquivRight fun e => ?_)
    rw [Equiv.ext_iff, ← e.forall_congr_right]
    simp only [strutPairs_apply]
    exact forall_congr' fun i => eq_comm
  · exact fun i => ⟨flipEnds_flipEnds i, fun h => (isEmpty_fixed_flipEnds _).false ⟨i, h⟩⟩
  · simp [mul_comm]
  · rw [Nat.card_eq_fintype_card]
    omega

/-- Struts glued to the legs join them in pairs. -/
theorem joinEnds_relabelLegs {k : Type*} [Field k] [Fintype L] [DecidableEq L] {K : ℕ}
    (e : Fin K × Bool ≃ L) (x : Space k L) {col : L → X} {φ : LegPairing col}
    (h : strutPairs e = φ.1) :
    joinEnds K (Space.relabelLegs k e.symm x) =
      Space.relabelLegs k (Equiv.equivOfIsEmpty {l : L // φ.1 l = l} Empty)
        (Space.contract k 0 φ.1 (fun l => (φ.2 l).1) x) := by
  rw [joinEnds, LinearMap.comp_apply, Space.contract_relabelLegs k 0 e.symm (fun l => (φ.2 l).1)
    flipEnds_flipEnds fun l => by
      obtain ⟨i, rfl⟩ := e.surjective l
      rw [← h, strutPairs_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply],
    LMO.relabelLegs_relabelLegs]
  exact congrArg (fun f => Space.relabelLegs k f _) (Subsingleton.elim _ _)

/-- The pairing of the formal Gaussian integral, for the matrix `1`, is the sum over the pairings of
the legs of each colour, up to the sign `(-1)^K` for `2 K` legs and with circles counted as zero. -/
theorem strutPairing_one {k : Type*} [Field k] [CharZero k] {p : ℕ} (D : TangleDiagram (Colour p)) :
    strutPairing (1 : Matrix (Colour p) (Colour p) k) (TangleSpace.of k (colourKinds p) D) =
      (-1 : k) ^ (Fintype.card D.L / 2) • gluePairs 0 D.site (D.graph.cls k) := by
  classical
  have h0 : strutPairing (1 : Matrix (Colour p) (Colour p) k) (TangleSpace.of k (colourKinds p) D) =
    glueThroughStruts 1 D.site (D.graph.cls k) := TangleSpace.lift_of _ _ _ _ _ _ _
  rw [h0]
  generalize D.graph.cls k = x
  generalize D.site = col
  rw [glueThroughStruts, LinearMap.smul_apply, LinearMap.sum_apply]
  have h1 : ∀ e : Fin (Fintype.card D.L / 2) × Bool ≃ D.L,
      (∏ j, (1 : Matrix (Colour p) (Colour p) k) (col (e (j, false))) (col (e (j, true)))) =
        if ∀ l, col (strutPairs e l) = col l then 1 else 0 := fun e => by
    simp only [Matrix.one_apply, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_univ,
      forall_true_left]
    refine if_congr ?_ rfl rfl
    rw [← e.forall_congr_right]
    simp only [strutPairs_apply, Prod.forall, Bool.forall_bool]
    exact forall_congr' fun j => ⟨fun h => ⟨h.symm, h⟩, fun h => h.2⟩
  have h2 : ∀ φ : LegPairing col, (∑ e : Fin (Fintype.card D.L / 2) × Bool ≃ D.L,
      if strutPairs e = φ.1 then joinEnds _ (Space.relabelLegs k e.symm x) else 0) =
        (2 ^ (Fintype.card D.L / 2) * (Fintype.card D.L / 2).factorial) •
          Space.relabelLegs k (Equiv.equivOfIsEmpty {l : D.L // φ.1 l = l} Empty)
            (Space.contract k 0 φ.1 (fun l => (φ.2 l).1) x) := fun φ => by
    rw [← Finset.sum_filter, Finset.sum_congr rfl fun e he =>
      joinEnds_relabelLegs e x (Finset.mem_filter.1 he).2, Finset.sum_const, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card, card_strutPairs fun l => ⟨(φ.2 l).1, (φ.2 l).2.1⟩]
  have h3 : ∀ e : Fin (Fintype.card D.L / 2) × Bool ≃ D.L,
      ((∏ j, (1 : Matrix (Colour p) (Colour p) k) (col (e (j, false))) (col (e (j, true)))) •
        (joinEnds _).comp (Space.relabelLegs k e.symm)) x = ∑ φ : LegPairing col,
          if strutPairs e = φ.1 then joinEnds _ (Space.relabelLegs k e.symm x) else 0 := fun e => by
    rw [h1]
    split_ifs with h
    · have he := strutPairs_involutive e
      rw [Finset.sum_eq_single ⟨strutPairs e, fun l => ⟨(he l).1, (he l).2, h l⟩⟩, if_pos rfl,
        one_smul]
      · rfl
      · exact fun φ _ hφ => if_neg fun h' => hφ (Subtype.ext h'.symm)
      · exact fun h' => absurd (Finset.mem_univ _) h'
    · rw [zero_smul, LinearMap.zero_apply, Finset.sum_eq_zero]
      exact fun φ _ => if_neg fun h' => h fun l => by rw [h']; exact (φ.2 l).2.2
  rw [Finset.sum_congr rfl fun e _ => h3 e, Finset.sum_comm, Finset.sum_congr rfl fun φ _ => h2 φ,
    ← Finset.smul_sum, gluePairs, LinearMap.sum_apply, ← Nat.cast_smul_eq_nsmul k, smul_smul]
  congr 1
  · have h4 : ((Fintype.card D.L / 2).factorial : k) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    push_cast
    field_simp
    rw [← mul_pow]
    norm_num
  · exact Finset.sum_congr (by congr!) fun φ _ => rfl

end Published2.NegativeIntegral.Sanity
