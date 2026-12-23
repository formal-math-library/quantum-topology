import Canon.Other.Proofs.Lemmas.Knot.Tangle.Absorb
import Canon.Other.Proofs.Lemmas.Knot.Tangle.PieceCrossings
import Canon.Other.Proofs.Lemmas.QuantumGroup.BeadLegs.Merge
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Beads
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Evaluation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TwistedRMatrix

/-!
# The bead calculus as products of beads on legs

With a core of legs that contains the powers of the balanced element, the value of the bead
calculus on a word of slices is a product of beads on the legs of its pieces times an element of
the core; the signed numbers of beads are the signed numbers of crossings of the pieces.

## Main definitions

* `Canon.FormalQuantumGroup.HasClass`: the truncated values converge to beads times the core.

## Main statements

* `Canon.FormalQuantumGroup.exists_hasClass_decorate`: the classes of the values on diagrams.
* `Canon.FormalQuantumGroup.rootPlace_invariant_mem`: without crossing numbers the invariant
  lies in the core.
-/

open scoped TensorProduct
open PowerSeries Canon.LegMerge

noncomputable section

namespace Canon.FormalQuantumGroup

open SlicedTangle SlicedTangle.StrandTrace

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} {N : ℕ}

/-- Spare legs outside a set. -/
theorem exists_spareLegs (S : Finset (Fin N)) {r : ℕ} (h : S.card + r ≤ N) :
    ∃ f : Fin r ↪ Fin N, ∀ i, f i ∉ S := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin r) (β := {x // x ∉ S})
    (by simp only [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe]; omega)
  exact ⟨f.trans (Function.Embedding.subtype _), fun i ↦ (f i).2⟩

omit [Fintype I] [DecidableEq I] in
/-- Joining a leg gives the classes of the legs renamed. -/
theorem inClass_rootJoin {B : BeadLegs (Fin N) (RootPower D.a d N)} (hB : B.merge = rootMerge D.a d)
    {S : Finset (Fin N)} {M : Fin N × Fin N →₀ ℤ} {y : RootPower D.a d N} (up : Bool)
    {p q : Fin N} (h : B.InClass S M y) (hpq : p ≠ q) (hp : p ∈ S) (hq : q ∈ S)
    (hS : S.card + 2 ≤ N) :
    B.InClass (S.erase q)
      (M.mapDomain (Prod.map (BeadLegs.renameLeg p q) (BeadLegs.renameLeg p q)))
      (rootJoin D.a d up p q y) := by
  obtain ⟨f, hf⟩ := exists_spareLegs S (r := 2) hS
  have hff : f 0 ≠ f 1 := f.injective.ne (by decide)
  cases up
  · have := h.merge hpq hp hq (hf 0) (hf 1) hff
    simpa [rootJoin, hB] using this
  · have h₁ := (h.merge hpq.symm hq hp (hf 0) (hf 1) hff).mono (Finset.erase_subset _ _)
    have h₂ := h₁.merge hpq hp hq (hf 0) (hf 1) hff
    rw [← Finsupp.mapDomain_comp, Prod.map_comp_map] at h₂
    have e : BeadLegs.renameLeg p q ∘ BeadLegs.renameLeg q p = BeadLegs.renameLeg p q := by
      funext x
      simp only [Function.comp_apply, BeadLegs.renameLeg]
      split_ifs <;> simp_all
    simpa [rootJoin, hB, e] using h₂

variable {hS : IsStandardData D d w} {K : Subring (RootPower D.a d N)}

/-- The classes of the values of the truncated calculus on the pieces converge to an element that
is a product of beads with the signed numbers `M`, pushed to the legs, times the core. -/
def HasClass (hK : IsLegCore hS K) {m : ℕ} (π : Fin m ↪ Fin N) (M : Fin m × Fin m →₀ ℤ)
    (W : ℕ → ⨂[k] _ : Fin m, TensorAlgebra k (Polynomial (Free I k))) : Prop :=
  ∃ z, hK.beadLegs.InClass (Finset.univ.image π) (M.mapDomain (Prod.map π π)) z ∧
    ∀ J, rootTensorValue D.a d N (placeWords k _ π (W J)) - z ∈ powerMultiples D.a d N (2 * J)

omit [Fintype I] [DecidableEq I] in
theorem sub_mem_powerMultiples_mul {j : ℕ} {a a' b b' : RootPower D.a d N}
    (ha : a - a' ∈ powerMultiples D.a d N j) (hb : b - b' ∈ powerMultiples D.a d N j) :
    a * b - a' * b' ∈ powerMultiples D.a d N j := by
  rw [show a * b - a' * b' = (a - a') * b + a' * (b - b') by rw [sub_mul, mul_sub]; abel]
  exact add_mem (mul_mem_powerMultiples b ha).2 (mul_mem_powerMultiples a' hb).1

omit [Fintype I] [DecidableEq I] in
theorem rootTensorValue_inLeg_letters (i : Fin N)
    (b : TensorAlgebra k (Polynomial (Free I k))) :
    rootTensorValue D.a d N (LegMerge.inLeg i (letters b)) =
      rootLeg D.a d i (mk D.a d (wordSeries b)) :=
  rootTensorValue_inLeg i _

variable {hK : IsLegCore hS K} {m : ℕ} {π : Fin m ↪ Fin N}
  {M : Fin m × Fin m →₀ ℤ} {W : ℕ → ⨂[k] _ : Fin m, TensorAlgebra k (Polynomial (Free I k))}

theorem HasClass.recount (h : HasClass hK π M W) {m' : ℕ} (e : m = m') :
    ∃ π' : Fin m' ↪ Fin N, HasClass hK π' (M.mapDomain (Prod.map (Fin.cast e) (Fin.cast e)))
      fun J ↦ BeadCalculus.recount k e (W J) := by
  subst e
  refine ⟨π, ?_⟩
  simpa [BeadCalculus.recount, Finsupp.mapDomain_id] using h

/-- A bead with values in the core joined to a piece keeps the class. -/
theorem HasClass.putBead (h : HasClass hK π M W) (i : Fin m) (up : Bool)
    {b : ℕ → TensorAlgebra k (Polynomial (Free I k))} {u : PowerSeries (Free I k)}
    (hb : ∀ J, ∀ l < J, coeff l (wordSeries (b J)) = coeff l u)
    (hu : ∀ p, rootLeg D.a d p (mk D.a d u) ∈ K) (hN : m + 3 ≤ N) :
    HasClass hK π M fun J ↦ BeadCalculus.putBead k i up (b J) (W J) := by
  obtain ⟨z, hz, hW⟩ := h
  set S := Finset.univ.image π with hSdef
  have hcard : S.card = m := by simp [hSdef, Finset.card_image_of_injective _ π.injective]
  obtain ⟨f, hf⟩ := exists_spareLegs S (r := 1) (by omega)
  set c := f 0
  have hc : ∀ j, π j ≠ c := fun j e ↦
    hf 0 ((show π j = f 0 from e) ▸ Finset.mem_image_of_mem π (Finset.mem_univ j))
  have hcS : c ∉ S := hf 0
  refine ⟨rootJoin D.a d up (π i) c (rootLeg D.a d c (mk D.a d u) * z), ?_, fun J ↦ ?_⟩
  · have h₁ := (BeadLegs.InClass.of_mem (B := hK.beadLegs) (S := insert c S) (hu c)
      (legSupp_mono (by simp) (rootLeg_mem_legSupp c _))).mul (hz.mono (Finset.subset_insert c S))
    have h₂ := inClass_rootJoin (D := D) rfl up h₁ (hc i)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem π (Finset.mem_univ i)))
      (Finset.mem_insert_self c S)
      (by rw [Finset.card_insert_of_notMem hcS, hcard]; omega)
    rw [Finset.erase_insert hcS, zero_add, ← Finsupp.mapDomain_comp, Prod.map_comp_map] at h₂
    convert h₂ using 3 <;>
      exact funext fun j ↦ by simp [BeadLegs.renameLeg, hc j]
  · rw [placeWords_putBead π i hc, ← rootJoin_rootTensorValue (hc i), ← map_sub]
    refine rootJoin_mem_powerMultiples (hc i) up ?_
    rw [map_mul, rootTensorValue_inLeg_letters]
    exact sub_mem_powerMultiples_mul (rootLeg_sub_mem c (hb J)) (hW J)

/-- A new piece with a bead with values in the core. -/
theorem HasClass.appendPiece (h : HasClass hK π M W)
    {b : ℕ → TensorAlgebra k (Polynomial (Free I k))} {u : PowerSeries (Free I k)}
    (hb : ∀ J, ∀ l < J, coeff l (wordSeries (b J)) = coeff l u)
    (hu : ∀ p, rootLeg D.a d p (mk D.a d u) ∈ K) (hN : m + 1 ≤ N) :
    ∃ π' : Fin (m + 1) ↪ Fin N, HasClass hK π' (M.mapDomain (Prod.map Fin.castSucc Fin.castSucc))
      fun J ↦ BeadCalculus.appendPiece k (b J) (W J) := by
  obtain ⟨z, hz, hW⟩ := h
  obtain ⟨f, hf⟩ := exists_spareLegs (Finset.univ.image π) (r := 1)
    (by rw [Finset.card_image_of_injective _ π.injective]; simpa using hN)
  have hc : f 0 ∉ Set.range π := by
    rintro ⟨j, hj⟩
    exact hf 0 (hj ▸ Finset.mem_image_of_mem π (Finset.mem_univ j))
  set π' : Fin (m + 1) ↪ Fin N :=
    ⟨Fin.snoc π (f 0), Fin.snoc_injective_iff.2 ⟨π.injective, hc⟩⟩ with hπ'
  have h₁ : ∀ i : Fin m, π' i.castSucc = π i := fun i ↦
    Fin.snoc_castSucc (α := fun _ ↦ Fin N) (f 0) π i
  have h₀ : π' (Fin.last m) = f 0 := Fin.snoc_last (α := fun _ ↦ Fin N) (f 0) π
  refine ⟨π', rootLeg D.a d (f 0) (mk D.a d u) * z, ?_, fun J ↦ ?_⟩
  · have hsub : Finset.univ.image π ⊆ Finset.univ.image π' := fun x hx ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_image.2 ⟨i.castSucc, Finset.mem_univ _, h₁ i⟩
    have h₂ := (BeadLegs.InClass.of_mem (B := hK.beadLegs) (S := Finset.univ.image π') (hu (f 0))
      (legSupp_mono (Finset.singleton_subset_iff.2 (Finset.mem_image.2
        ⟨Fin.last m, Finset.mem_univ _, h₀⟩)) (rootLeg_mem_legSupp (f 0) _))).mul (hz.mono hsub)
    rw [zero_add] at h₂
    rw [← Finsupp.mapDomain_comp, Prod.map_comp_map, show π' ∘ Fin.castSucc = π from funext h₁]
    exact h₂
  · rw [placeWords_appendPiece π π' h₁, map_mul, rootTensorValue_inLeg_letters, h₀]
    exact sub_mem_powerMultiples_mul (rootLeg_sub_mem (f 0) (hb J)) (hW J)

/-- Two pieces joined through a bead with values in the core. -/
theorem HasClass.joinPieces {m : ℕ} {π : Fin (m + 1) ↪ Fin N}
    {M : Fin (m + 1) × Fin (m + 1) →₀ ℤ}
    {W : ℕ → ⨂[k] _ : Fin (m + 1), TensorAlgebra k (Polynomial (Free I k))}
    (h : HasClass hK π M W) (i j : Fin (m + 1)) (hij : i ≠ j) (up : Bool)
    {b : ℕ → TensorAlgebra k (Polynomial (Free I k))} {u : PowerSeries (Free I k)}
    (hb : ∀ J, ∀ l < J, coeff l (wordSeries (b J)) = coeff l u)
    (hu : ∀ p, rootLeg D.a d p (mk D.a d u) ∈ K) (hN : m + 3 ≤ N) :
    ∃ π' : Fin m ↪ Fin N,
      HasClass hK π' (M.mapDomain (Prod.map (absorb i j hij) (absorb i j hij)))
        fun J ↦ BeadCalculus.joinPieces k i j hij up (b J) (W J) := by
  obtain ⟨z, hz, hW⟩ := h
  set π' : Fin m ↪ Fin N := (Fin.succAboveEmb j).trans π
  have h' : ∀ l, π' l = π (j.succAbove l) := fun l ↦ rfl
  have hne : π i ≠ π j := π.injective.ne hij
  set p := π (if up then i else j)
  refine ⟨π', rootJoin D.a d up (π i) (π j) (rootLeg D.a d p (mk D.a d u) * z), ?_, fun J ↦ ?_⟩
  · have hp : p ∈ Finset.univ.image π := Finset.mem_image_of_mem π (Finset.mem_univ _)
    have h₁ := (BeadLegs.InClass.of_mem (B := hK.beadLegs) (S := Finset.univ.image π) (hu p)
      (legSupp_mono (Finset.singleton_subset_iff.2 hp) (rootLeg_mem_legSupp p _))).mul hz
    have h₂ := inClass_rootJoin (D := D) rfl up h₁ hne
      (Finset.mem_image_of_mem π (Finset.mem_univ i))
      (Finset.mem_image_of_mem π (Finset.mem_univ j))
      (by rw [Finset.card_image_of_injective _ π.injective]; simpa using hN)
    rw [zero_add, ← Finsupp.mapDomain_comp, Prod.map_comp_map] at h₂
    have hS' : (Finset.univ.image π).erase (π j) = Finset.univ.image π' := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx, a, rfl⟩
        obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq (fun e : a = j ↦ hx (by rw [e]))
        exact ⟨s, rfl⟩
      · rintro ⟨s, rfl⟩
        exact ⟨π.injective.ne (Fin.succAbove_ne j s), _, rfl⟩
    rw [hS'] at h₂
    rw [← Finsupp.mapDomain_comp, Prod.map_comp_map]
    convert h₂ using 3 <;>
      exact funext fun x ↦ by
        rw [Function.comp_apply, h', succAbove_absorb, Function.comp_apply, BeadLegs.renameLeg]
        split_ifs <;> simp_all
  · rw [placeWords_joinPieces π π' i j hij h', ← rootJoin_rootTensorValue hne, ← map_sub]
    refine rootJoin_mem_powerMultiples hne up ?_
    rw [map_mul, rootTensorValue_inLeg_letters]
    exact sub_mem_powerMultiples_mul (rootLeg_sub_mem p (hb J)) (hW J)

omit [Fintype I] [DecidableEq I] in
/-- The twisted crossing element in two legs. -/
theorem rootTensorValue_pairWord_sub_mem (d : I → kˣ) {c c' : Fin N} (h : c ≠ c') (upi upj : Bool)
    (J : ℕ) (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    rootTensorValue D.a d N
        (pairWord k _ (legTrunc d J) c c' upi upj (pairTrunc J u)) -
      rootPlace D.a d (pairLeg h) (rootMk D.a d 2
        (HAdic.squareParameter (k := k) (legTwist d upi upj u))) ∈
      powerMultiples D.a d N (2 * J) := by
  have key : ∀ z : Polynomial (Free I k) ⊗[k] Polynomial (Free I k),
      rootTensorValue D.a d N (pairWord k _ (legTrunc d J) c c' upi upj z) -
        rootPlace D.a d (pairLeg h) (rootMk D.a d 2
          (HAdic.squareParameter (k := k) (legTwist d upi upj (pairSeries z)))) ∈
        powerMultiples D.a d N (2 * J) := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add]
      rw [add_sub_add_comm]
      exact add_mem hx hy
    | tmul x y =>
      have hleg : ∀ (b : Bool) (z : Polynomial (Free I k)), ∀ l < J,
          coeff l (wordSeries (legTrunc d J b z)) =
            coeff l (strandTwist d b (z : PowerSeries (Free I k))) := fun b z l hl ↦ by
        cases b
        · simp [legTrunc, strandTwist]
        · simp only [legTrunc, LinearMap.comp_apply, if_true, wordSeries_ι, strandTwist,
            antipodeLinear_apply]
          exact coeff_antipodeTrunc d z hl
      rw [pairSeries_tmul, legTwist_legs, map_mul, map_mul, ← rootLeg_mk, ← rootLeg_mk, map_mul,
        rootPlace_rootLeg, rootPlace_rootLeg, pairLeg_zero, pairLeg_one]
      simp only [pairWord, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, LinearMap.mul_apply']
      rw [map_mul, rootTensorValue_inLeg_letters, rootTensorValue_inLeg_letters]
      exact sub_mem_powerMultiples_mul (rootLeg_sub_mem c (hleg upi x))
        (rootLeg_sub_mem c' (hleg upj y))
  have := add_mem (key (pairTrunc J u)) (rootPlace_mem_powerMultiples (pairLeg h)
    (rootMk_squareParameter_sub_mem (a := D.a) (d := d) fun l hl ↦
      coeff_legTwist_congr d upi upj (v := u)
        (fun l' hl' ↦ coeff_pairSeries_pairTrunc u hl') hl))
  rwa [map_sub, sub_add_sub_cancel] at this

/-- A maximum pushes the signed numbers forward. -/
theorem HasClass.addCap {s : List (TangleEnd Unit)} (l r : List (TangleEnd Unit))
    (a : TangleEnd Unit) (p : StrandTrace s (l ++ ([a, a.flip] ++ r)))
    {π : Fin p.numPieces ↪ Fin N} {M : Fin p.numPieces × Fin p.numPieces →₀ ℤ}
    {W : ℕ → BeadCalculus.Words k (Polynomial (Free I k)) p} (h : HasClass hK π M W)
    {b : ℕ → TensorAlgebra k (Polynomial (Free I k))} {u : PowerSeries (Free I k)}
    (hu : ∀ q, rootLeg D.a d q (mk D.a d u) ∈ K)
    (hb : ∀ J, ∀ l < J, coeff l (wordSeries (b J)) = coeff l u) (hN : p.numPieces + 4 ≤ N) :
    ∃ π' : Fin (p.addCap l r a).numPieces ↪ Fin N,
      HasClass hK π' (M.mapDomain (Prod.map (capPiece l r a p) (capPiece l r a p)) + 0)
        fun J ↦ BeadCalculus.addCap (fun _ ↦ b J) l r a p (W J) := by
  rw [add_zero]
  obtain ⟨_ | q, top, bottom⟩ := p
  · exact (top (middle l [a, a.flip] r ⟨0, by simp⟩)).elim0
  have hq : q + 5 ≤ N := hN
  by_cases hij : top (middle l [a, a.flip] r ⟨0, by simp⟩) =
    top (middle l [a, a.flip] r ⟨1, by simp⟩)
  · obtain ⟨π', hπ'⟩ := (h.putBead _ true hb hu (show q + 1 + 3 ≤ N by omega)).recount
      (m' := (StrandTrace.addCap (s := s) l r a ⟨q + 1, top, bottom⟩).numPieces)
      (by rw [StrandTrace.addCap, dif_pos hij])
    refine ⟨π', ?_⟩
    simp only [capPiece, BeadCalculus.addCap, dif_pos hij]
    exact hπ'
  · obtain ⟨π₁, h₁⟩ := h.joinPieces _ _ hij a.2 hb hu (show q + 3 ≤ N by omega)
    obtain ⟨π', hπ'⟩ := h₁.recount
      (m' := (StrandTrace.addCap (s := s) l r a ⟨q + 1, top, bottom⟩).numPieces)
      (by rw [StrandTrace.addCap, dif_neg hij])
    refine ⟨π', ?_⟩
    rw [← Finsupp.mapDomain_comp, Prod.map_comp_map] at hπ'
    simp only [capPiece, BeadCalculus.addCap, dif_neg hij]
    exact hπ'

variable (hg : ∀ (p : Fin N) (e : ℤ), rootLeg D.a d p (mk D.a d (balancedSeries D d w e)) ∈ K)
include hg

/-- The two legs of a crossing add a bead with the sign of the crossing. -/
theorem HasClass.putLegs (h : HasClass hK π M W) (i j : Fin m) (upi upj o : Bool)
    (hN : m + 4 ≤ N) :
    HasClass hK π (M + Finsupp.single (i, j) (if o == (upi == upj) then (1 : ℤ) else -1))
      fun J ↦ BeadCalculus.putLegs k (legTrunc d J) i j upi upj (crossingTrunc D d w hS J o)
        (W J) := by
  obtain ⟨z, hz, hW⟩ := h
  set S := Finset.univ.image π with hSdef
  have hcard : S.card = m := by simp [hSdef, Finset.card_image_of_injective _ π.injective]
  obtain ⟨f, hf⟩ := exists_spareLegs S (r := 2) (by omega)
  set c := f 0
  set c' := f 1
  have hcc : c ≠ c' := f.injective.ne (by decide)
  have hcS : ∀ l, f l ∉ S := hf
  have hc : ∀ l l', π l ≠ f l' := fun l l' e ↦
    hcS l' (e ▸ Finset.mem_image_of_mem π (Finset.mem_univ l))
  set φ := rootPlace D.a d (pairLeg hcc)
  set ρ : PowerSeries (⨂[k] _ : Fin 2, Free I k) →+* RootPower D.a d N :=
    φ.toRingHom.comp ((rootMk D.a d 2).comp (HAdic.squareParameter (k := k))).toRingHom with hρ
  set T : Finset (Fin N) := {c, c'} with hT
  have hbal : balancedSubring d D w ≤ (K ⊓ legSupp D.a d T).comap ρ := by
    refine Subring.closure_le.2 ?_
    rintro _ ⟨l, e, rfl⟩
    have : ρ (legSeries (k := k) l (balancedSeries D d w e)) =
        rootLeg D.a d (pairLeg hcc l) (mk D.a d (balancedSeries D d w e)) :=
      (congrArg φ (rootLeg_mk l _).symm).trans (rootPlace_rootLeg _ _ _)
    refine Subring.mem_comap.2 ?_
    rw [this]
    refine ⟨hg _ _, legSupp_mono ?_ (rootLeg_mem_legSupp _ _)⟩
    fin_cases l <;> simp [hT]
  obtain ⟨G, hG, G', hG', hGR⟩ := exists_legTwist_crossing hS o upi upj
  set e := o == (upi == upj)
  set u := if o then rMatrixSeries D d w hS else rMatrixInvSeries D d w hS with hu
  have hρu : ρ (legTwist d upi upj u) =
      ρ G * (hK.beadLegs.signedBead ((c, c'), e) : RootPower D.a d N) * ρ G' := by
    have hval : (hK.beadLegs.signedBead ((c, c'), e) : RootPower D.a d N) =
        ρ (if e then rMatrixSeries D d w hS else rMatrixInvSeries D d w hS) := by
      simp only [BeadLegs.signedBead, IsLegCore.beadLegs, legBead, dif_neg hcc]
      split_ifs <;> rfl
    rw [hval, ← map_mul, ← map_mul]
    exact congrArg φ (congrArg (toRootPower D.a d 2)
      ((RingCon.eq _).2 ((TwoSidedIdeal.rel_iff _ _ _).2 hGR)))
  have hZ : hK.beadLegs.InClass T (Finsupp.single (c, c') (if e then (1 : ℤ) else -1))
      (ρ (legTwist d upi upj u)) := by
    rw [hρu]
    have h₁ := ((BeadLegs.InClass.of_mem (B := hK.beadLegs) (Subring.mem_comap.1 (hbal hG)).1
      (Subring.mem_comap.1 (hbal hG)).2).mul (BeadLegs.InClass.signedBead ((c, c'), e)
        (by simp [hT]) (by simp [hT]))).mul (BeadLegs.InClass.of_mem (B := hK.beadLegs)
          (Subring.mem_comap.1 (hbal hG')).1 (Subring.mem_comap.1 (hbal hG')).2)
    simpa using h₁
  refine ⟨rootJoin D.a d upi (π i) c (rootJoin D.a d upj (π j) c'
    (ρ (legTwist d upi upj u) * z)), ?_, fun J ↦ ?_⟩
  · have hUcard : (S ∪ T).card ≤ m + 2 :=
      (Finset.card_union_le _ _).trans (by simp [hT, hcc, hcard])
    have h₁ := (hZ.mono (Finset.subset_union_right (s₁ := S))).mul
      (hz.mono (Finset.subset_union_left (s₂ := T)))
    have h₂ := inClass_rootJoin (D := D) rfl upj h₁ (hc j 1)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem π (Finset.mem_univ j)))
      (Finset.mem_union_right _ (by simp [hT, c'])) (by omega)
    have h₃ := inClass_rootJoin (D := D) rfl upi h₂ (hc i 0)
      (Finset.mem_erase.2 ⟨hc i 1, Finset.mem_union_left _
        (Finset.mem_image_of_mem π (Finset.mem_univ i))⟩)
      (Finset.mem_erase.2 ⟨hcc, Finset.mem_union_right _ (by simp [hT, c])⟩)
      (le_trans (Nat.add_le_add_right (Finset.card_erase_le.trans hUcard) 2) hN)
    have hS' : ((S ∪ T).erase c').erase c = S := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_union, hT, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨by tauto, fun hx ↦ ⟨?_, ?_, Or.inl hx⟩⟩
      · rintro rfl; exact hcS 0 hx
      · rintro rfl; exact hcS 1 hx
    rw [hS', ← Finsupp.mapDomain_comp, Prod.map_comp_map, Finsupp.mapDomain_add,
      ← Finsupp.mapDomain_comp, Prod.map_comp_map, Finsupp.mapDomain_single] at h₃
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, add_comm]
    convert h₃ using 3
    · have h01 : f 0 ≠ f 1 := hcc
      simp [BeadLegs.renameLeg, c, c', h01, hc j 0]
    · funext l
      simp [BeadLegs.renameLeg, hc _ 1, hc _ 0, Prod.map]

  · rw [placeWords_putLegs π i j (fun l ↦ hc l 0) (fun l ↦ hc l 1) hcc,
      ← rootJoin_rootTensorValue (hc i 0), ← rootJoin_rootTensorValue (hc j 1), ← map_sub,
      ← map_sub]
    refine rootJoin_mem_powerMultiples (hc i 0) upi (rootJoin_mem_powerMultiples (hc j 1) upj ?_)
    rw [map_mul]
    refine sub_mem_powerMultiples_mul ?_ (hW J)
    exact rootTensorValue_pairWord_sub_mem d hcc upi upj J u

/-- A slice pushes the signed numbers forward and adds its crossing. -/
theorem HasClass.addSlice {s : List (TangleEnd Unit)} (x : Slice Unit (NoCoupon Unit))
    (p : StrandTrace s x.src) {π : Fin p.numPieces ↪ Fin N}
    {M : Fin p.numPieces × Fin p.numPieces →₀ ℤ}
    {W : ℕ → BeadCalculus.Words k (Polynomial (Free I k)) p} (h : HasClass hK π M W)
    (hN : p.numPieces + 4 ≤ N) :
    ∃ π' : Fin (StrandTrace.addSlice x p).numPieces ↪ Fin N,
      HasClass hK π' (M.mapDomain (Prod.map (slicePiece x p) (slicePiece x p)) + sliceCrossing x p)
        fun J ↦ BeadCalculus.addSlice (legTrunc d J) (crossingTrunc D d w hS J)
          (cupTrunc D d w J) (capTrunc D d w J) x p (W J) := by
  have hone : ∀ q, rootLeg D.a d q (mk D.a d 1) ∈ K := fun q ↦ by
    rw [map_one, map_one]; exact K.one_mem
  have htr : ∀ (u : PowerSeries (Free I k)) J, ∀ l < J,
      coeff l (wordSeries (TensorAlgebra.ι k (trunc J u))) = coeff l u := fun u J l hl ↦ by
    simp [coeff_trunc, hl]
  obtain ⟨l, g, r⟩ := x
  cases g with
  | crossing a b o =>
    refine ⟨π, ?_⟩
    set i := p.top (middle l [a, b] r ⟨0, by simp⟩)
    set j := p.top (middle l [a, b] r ⟨1, by simp⟩)
    have e : M.mapDomain (Prod.map (_root_.id : Fin p.numPieces → _) _root_.id) = M :=
      Finsupp.mapDomain_id
    cases o
    · have := h.putLegs hg i j a.2 b.2 false hN
      rw [← e] at this
      exact this
    · have := h.putLegs hg j i b.2 a.2 true hN
      rw [← e, show (b.2 == a.2) = (a.2 == b.2) from Bool.beq_comm] at this
      exact this
  | cup a =>
    obtain ⟨π', hπ'⟩ : ∃ π' : Fin (p.numPieces + 1) ↪ Fin N, HasClass hK π'
        (M.mapDomain (Prod.map Fin.castSucc Fin.castSucc))
        fun J ↦ BeadCalculus.appendPiece k (cupTrunc D d w J a) (W J) := by
      obtain ⟨x₀, b⟩ := a
      cases b
      · exact h.appendPiece (u := balancedSeries D d w 1)
          (fun J l hl ↦ by simpa [cupTrunc] using htr _ J l hl) (fun q ↦ hg q 1) (by omega)
      · exact h.appendPiece (u := 1) (fun J l hl ↦ by simp [cupTrunc]) hone (by omega)
    refine ⟨π', ?_⟩
    simp only [slicePiece, sliceCrossing, add_zero, BeadCalculus.addSlice, BeadCalculus.addCup]
    exact hπ'
  | cap a =>
    obtain ⟨u, hu, hb⟩ : ∃ u, (∀ q, rootLeg D.a d q (mk D.a d u) ∈ K) ∧ ∀ J, ∀ l < J,
        coeff l (wordSeries (capTrunc D d w J a)) = coeff l u := by
      obtain ⟨x₀, b⟩ := a
      cases b
      · exact ⟨1, hone, fun J l hl ↦ by simp [capTrunc]⟩
      · exact ⟨_, fun q ↦ hg q (-1), fun J l hl ↦ by simpa [capTrunc] using htr _ J l hl⟩
    exact h.addCap l r a p hu hb hN
  | coupon box => exact nomatch box

/-- A word of slices pushes the signed numbers forward and adds its crossings. -/
theorem HasClass.addWord {s : List (TangleEnd Unit)} : ∀ {t u : List (TangleEnd Unit)}
    (v : List (Slice Unit (NoCoupon Unit))) (hv : IsPath t v u) (p : StrandTrace s t)
    {π : Fin p.numPieces ↪ Fin N} {M : Fin p.numPieces × Fin p.numPieces →₀ ℤ}
    {W : ℕ → BeadCalculus.Words k (Polynomial (Free I k)) p}, HasClass hK π M W →
      p.numPieces + v.length + 4 ≤ N →
      ∃ π' : Fin (p.addWord v hv).numPieces ↪ Fin N, HasClass hK π' (wordCrossings v hv p M)
        fun J ↦ BeadCalculus.addWord (legTrunc d J) (crossingTrunc D d w hS J)
          (cupTrunc D d w J) (capTrunc D d w J) v hv p (W J) := by
  intro t u v
  induction v generalizing t with
  | nil =>
    intro hv p π M W h _
    cases hv
    refine ⟨π, ?_⟩
    have e : wordCrossings (s := s) [] (rfl : IsPath u [] u) p M = M := wordCrossings_nil rfl p M
    refine cast (congrArg₂ (HasClass hK π) e.symm (funext fun J ↦ ?_)) h
    simp [BeadCalculus.addWord, BeadCalculus.recount]
    change W J = PiTensorProduct.reindex k (fun _ ↦ TensorAlgebra k (Polynomial (Free I k)))
      (Equiv.refl (Fin p.numPieces)) (W J)
    rw [PiTensorProduct.reindex_refl]
    rfl
  | cons y v ih =>
    intro hv p π M W h hN
    obtain ⟨h₁, h₂⟩ := hv
    cases h₁
    obtain ⟨π₁, hπ₁⟩ := h.addSlice hg y p (by simp at hN; omega)
    have hle : (StrandTrace.addSlice y p).numPieces ≤ p.numPieces + 1 := by
      obtain ⟨l, g, r⟩ := y
      cases g with
      | crossing a b o => exact Nat.le_succ _
      | cup a => exact le_rfl
      | cap a =>
        obtain ⟨_ | q, top, bottom⟩ := p
        · exact (top (middle l [a, a.flip] r ⟨0, by simp⟩)).elim0
        · simp only [StrandTrace.addSlice, StrandTrace.addCap]
          split_ifs <;> simp only [StrandTrace.numPieces] <;> omega
      | coupon box => exact nomatch box
    obtain ⟨π', hπ'⟩ := ih h₂ _ hπ₁ (by simp at hN; omega)
    refine ⟨π', ?_⟩
    refine cast (congrArg₂ (HasClass hK π') (wordCrossings_cons y v ⟨rfl, h₂⟩ p M).symm
      (funext fun J ↦ ?_)) hπ'
    simp [BeadCalculus.addWord, BeadCalculus.recount]
    rfl

/-- On a diagram the calculus gives beads numbered by the crossings of the pieces. -/
theorem exists_hasClass_decorate {s t : List (TangleEnd Unit)}
    (T : SlicedTangle Unit (NoCoupon Unit) s t) (hK : IsLegCore hS K)
    (hN : s.length + T.slices.length + 4 ≤ N) :
    ∃ π : Fin T.strandTrace.numPieces ↪ Fin N, HasClass hK π T.pieceCrossings fun J ↦
      BeadCalculus.decorate (legTrunc d J) (crossingTrunc D d w hS J) (cupTrunc D d w J)
        (capTrunc D d w J) T := by
  refine HasClass.addWord hg T.slices T.isPath (StrandTrace.initial s)
    (π := (Fin.castLEEmb (by omega) : Fin s.length ↪ Fin N)) (M := 0)
    (W := fun _ ↦ PiTensorProduct.tprod k fun _ ↦ 1) ⟨1, ?_, fun J ↦ ?_⟩ hN
  · rw [Finsupp.mapDomain_zero]
    exact .of_mem K.one_mem (one_mem _)
  · have e : ∀ π : Fin s.length ↪ Fin N, rootTensorValue D.a d N (placeWords k _ π
        (PiTensorProduct.tprod k fun _ ↦ (1 : TensorAlgebra k (Polynomial (Free I k))))) = 1 :=
      fun π ↦ by
        rw [placeWords_tprod, ← map_one (rootTensorValue D.a d N), PiTensorProduct.one_def]
        refine congrArg _ (congrArg (PiTensorProduct.tprod k) (funext fun j ↦ ?_))
        by_cases hj : ∃ l, π l = j
        · obtain ⟨l, rfl⟩ := hj
          simp [π.injective.extend_apply, letters]
        · rw [Function.extend_apply' _ _ _ hj]
    exact (e _).symm ▸ (sub_self (1 : RootPower D.a d N)).symm ▸ zero_mem _

/-- The invariant of a bottom tangle without crossing numbers of its components, placed in legs,
lies in the core. -/
theorem rootPlace_invariant_mem {n : ℕ} (T : BottomTangleDiagram n) (hK : IsLegCore hS K)
    (hT : T.diagram.pieceCrossings = 0) (hN : 2 * n + T.diagram.slices.length + 4 ≤ N) :
    ∃ σ : Fin n ↪ Fin N, rootPlace D.a d σ (rootUniversalInvariant D d w hS T) ∈ K := by
  obtain ⟨π, z, hz, hW⟩ := exists_hasClass_decorate (hS := hS) hg T.diagram hK
    (by simpa [List.length_flatten, mul_comm] using hN)
  rw [hT, Finsupp.mapDomain_zero] at hz
  refine ⟨(Equiv.ofBijective _ T.bijective_component).toEmbedding.trans π, ?_⟩
  suffices e : rootPlace D.a d ((Equiv.ofBijective _ T.bijective_component).toEmbedding.trans π)
      (rootUniversalInvariant D d w hS T) = z from e ▸ hz.mem_core
  refine sub_eq_zero.1 (rootPower_eq_zero _ fun J ↦ ?_)
  obtain ⟨y, hy⟩ := mem_powerMultiples.1
    (add_mem (rootPlace_invariant_sub_mem D hS T J π) (hW J))
  rw [sub_add_sub_cancel] at hy
  exact ⟨(X : PowerSeries k) ^ J • y, by rw [smul_smul, ← pow_add, ← two_mul, hy]⟩

end Canon.FormalQuantumGroup

end
