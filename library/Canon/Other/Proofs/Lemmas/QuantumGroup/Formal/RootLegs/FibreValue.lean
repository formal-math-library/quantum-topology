import Canon.Other.Proofs.Lemmas.Algebra.BlockProd
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.BlockMerge
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.CommutatorTwoLegs
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Calculus
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.CapPairs
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.LegProd

/-!
# Values of pieces made of the legs of a tensor power

The pieces of the bead calculus are unions of positions: `g` says on which piece a position lies.
With the antipode in the legs of the upward positions and the legs multiplied along the pieces in
the order of the positions, a crossing multiplies the element on the positions on the right, a
maximum joins two pieces, and maxima over all the pairs of neighbours give the caps of the pairs
followed by the products over the fibres.

## Main definitions

* `Canon.FormalQuantumGroup.sideValue`: the antipode in the upward legs.
* `Canon.FormalQuantumGroup.pieceValue`: the value on the pieces.
* `Canon.FormalQuantumGroup.HasPieceValue`: the truncated values converge to such a value.

## Main statements

* `Canon.FormalQuantumGroup.HasPieceValue.putLegs`: a crossing.
* `Canon.FormalQuantumGroup.HasPieceValue.joinPieces`: a maximum.
-/

open scoped TensorProduct
open Function PowerSeries Canon.LegMerge

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w) {m n N : ℕ}

/-- The antipode in the legs of the upward positions. -/
def sideValue (sd : Fin m → Bool) : RootPower D.a d m →ₗ[PowerSeries k] RootPower D.a d m :=
  (legAction h (σ := id) (side := sd) fun _ _ hij ↦ Or.inl hij).toLinearMap.flip 1

theorem sideValue_legProd (sd : Fin m → Bool) (x : Fin m → RootPower D.a d 1) :
    sideValue h sd (legProd D.a d m x) =
      legProd D.a d m fun i ↦ if sd i then rootAntipode h (x i) else x i := by
  rw [sideValue, LinearMap.flip_apply, AlgHom.toLinearMap_apply, legAction_legProd]

theorem sideValue_one (sd : Fin m → Bool) : sideValue h sd 1 = 1 := by
  simp [sideValue]

/-- A factor put into a position goes behind its leg, in front of it after the antipode on an
upward position. -/
theorem sideValue_mul_singleLeg (sd : Fin m → Bool) (V : RootPower D.a d m) (p : Fin m)
    (y : RootPower D.a d 1) :
    sideValue h sd (V * rootPlace D.a d (singleLeg p) y) =
      if sd p then rootPlace D.a d (singleLeg p) (rootAntipode h y) * sideValue h sd V
      else sideValue h sd V * rootPlace D.a d (singleLeg p) y := by
  refine LinearMap.congr_fun (linearMap_ext_legProd
    (F := sideValue h sd ∘ₗ LinearMap.mulRight (PowerSeries k) (rootPlace D.a d (singleLeg p) y))
    (G := if sd p
      then LinearMap.mulLeft (PowerSeries k) (rootPlace D.a d (singleLeg p) (rootAntipode h y)) ∘ₗ
        sideValue h sd
      else LinearMap.mulRight (PowerSeries k) (rootPlace D.a d (singleLeg p) y) ∘ₗ sideValue h sd)
    fun x ↦ ?_) V |>.trans ?_
  · simp only [LinearMap.comp_apply, LinearMap.mulRight_apply]
    rw [← legProd_mulSingle, ← map_mul, sideValue_legProd]
    cases hp : sd p <;>
      simp only [if_true, Bool.false_eq_true, if_false, LinearMap.comp_apply,
        LinearMap.mulRight_apply, LinearMap.mulLeft_apply, sideValue_legProd,
        ← legProd_mulSingle] <;>
      rw [← map_mul] <;> refine congrArg _ (funext fun i ↦ ?_) <;>
      rcases eq_or_ne i p with rfl | hi <;> simp [rootAntipode_mul, *]
  · cases sd p <;> rfl

/-- The value on the pieces `g`, placed in the legs `π`. -/
def pieceValue (sd : Fin m → Bool) (g : Fin m → Fin n) (π : Fin n ↪ Fin N) :
    RootPower D.a d m →ₗ[PowerSeries k] RootPower D.a d N :=
  (rootPlace D.a d π).toLinearMap ∘ₗ blockMerge D.a d g ∘ₗ sideValue h sd

theorem pieceValue_one (sd : Fin m → Bool) (g : Fin m → Fin n) (π : Fin n ↪ Fin N) :
    pieceValue h sd g π 1 = 1 := by
  simp only [pieceValue, LinearMap.comp_apply, sideValue_one, AlgHom.toLinearMap_apply]
  rw [← map_one (legProd D.a d m), blockMerge_legProd, blockProd_one, map_one, map_one]

/-- The upward positions come first in their pieces and the downward ones last. -/
def IsExtremal (sd : Fin m → Bool) (g : Fin m → Fin n) : Prop :=
  ∀ p q, g q = g p → if sd p then p ≤ q else q ≤ p

omit [Fintype I] [DecidableEq I] in
/-- An element joined from a spare leg to a leg of a placed element. -/
theorem rootJoin_rootLeg_mul (π : Fin n ↪ Fin N) (i : Fin n) {c : Fin N} (hc : ∀ l, π l ≠ c)
    (up : Bool) (y : RootPower D.a d 1) (X : RootPower D.a d n) :
    rootJoin D.a d up (π i) c (rootPlace D.a d (singleLeg c) y * rootPlace D.a d π X) =
      rootPlace D.a d π (if up then rootPlace D.a d (singleLeg i) y * X
        else X * rootPlace D.a d (singleLeg i) y) := by
  refine LinearMap.congr_fun (linearMap_ext_legProd
    (F := ({
      toFun := fun X ↦ rootJoin D.a d up (π i) c
        (rootPlace D.a d (singleLeg c) y * rootPlace D.a d π X)
      map_add' := fun X X' ↦ by simp [mul_add]
      map_smul' := fun r X ↦ by
        rw [map_smul, mul_smul_comm, RingHom.id_apply]
        cases up <;> simp [rootJoin, rootMerge_smul (hc i), rootMerge_smul (hc i).symm] } :
      RootPower D.a d n →ₗ[PowerSeries k] RootPower D.a d N))
    (G := (rootPlace D.a d π).toLinearMap ∘ₗ (if up
      then LinearMap.mulLeft (PowerSeries k) (rootPlace D.a d (singleLeg i) y)
      else LinearMap.mulRight (PowerSeries k) (rootPlace D.a d (singleLeg i) y)))
    fun x ↦ ?_) X |>.trans ?_
  · have hxc : extend π x 1 c = 1 := extend_apply' _ _ _ fun ⟨l, hl⟩ ↦ hc l hl
    show rootJoin D.a d up (π i) c
        (rootPlace D.a d (singleLeg c) y * rootPlace D.a d π (legProd D.a d n x)) = _
    rw [LinearMap.comp_apply, rootPlace_legProd, ← legProd_mulSingle, ← map_mul]
    have hi : π i ≠ c := hc i
    cases up
    · simp only [rootJoin, Bool.false_eq_true, if_false, rootMerge_legProd hi,
        LinearMap.mulRight_apply, AlgHom.toLinearMap_apply]
      rw [← legProd_mulSingle i y, ← map_mul, rootPlace_legProd]
      refine congrArg _ (funext fun l ↦ ?_)
      rw [mergeFactors_apply]
      by_cases hl : ∃ j, π j = l
      · obtain ⟨j, rfl⟩ := hl
        rcases eq_or_ne j i with rfl | hj
        · simp [hc j, π.injective.extend_apply, hxc]
        · simp [hc j, hj, π.injective.ne hj, π.injective.extend_apply]
      · rw [extend_apply' _ _ _ hl]
        rcases eq_or_ne l c with rfl | hlc
        · simp
        · simp [hlc, show l ≠ π i from fun e ↦ hl ⟨i, e.symm⟩, extend_apply' _ _ _ hl]
    · simp only [rootJoin, if_true, AddMonoidHom.comp_apply, rootMerge_legProd hi.symm,
        rootMerge_legProd hi, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
      rw [← legProd_mulSingle i y, ← map_mul, rootPlace_legProd]
      refine congrArg _ (funext fun l ↦ ?_)
      simp only [mergeFactors_apply]
      by_cases hl : ∃ j, π j = l
      · obtain ⟨j, rfl⟩ := hl
        rcases eq_or_ne j i with rfl | hj
        · simp [hc j, hi.symm, π.injective.extend_apply, hxc]
        · simp [hc j, hj, π.injective.ne hj, π.injective.extend_apply]
      · rw [extend_apply' _ _ _ hl]
        rcases eq_or_ne l c with rfl | hlc
        · simp
        · simp [hlc, show l ≠ π i from fun e ↦ hl ⟨i, e.symm⟩, extend_apply' _ _ _ hl]
  · cases up <;> rfl

/-- A bead joined to the piece of a position is a factor on the position. -/
theorem rootJoin_pieceValue {sd : Fin m → Bool} {g : Fin m → Fin n} (hg : IsExtremal sd g)
    (π : Fin n ↪ Fin N) {c : Fin N} (hc : ∀ l, π l ≠ c) (p : Fin m) (V : RootPower D.a d m)
    (y : RootPower D.a d 1) :
    rootJoin D.a d (sd p) (π (g p)) c
        (rootPlace D.a d (singleLeg c) (if sd p then rootAntipode h y else y) *
          pieceValue h sd g π V) =
      pieceValue h sd g π (V * rootPlace D.a d (singleLeg p) y) := by
  simp only [pieceValue, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [rootJoin_rootLeg_mul π (g p) hc, sideValue_mul_singleLeg]
  refine congrArg _ ?_
  cases hp : sd p <;> simp only [if_true, Bool.false_eq_true, if_false]
  · refine (LinearMap.congr_fun (linearMap_ext_legProd
      (F := blockMerge D.a d g ∘ₗ LinearMap.mulRight (PowerSeries k)
        (rootPlace D.a d (singleLeg p) y))
      (G := LinearMap.mulRight (PowerSeries k) (rootPlace D.a d (singleLeg (g p)) y) ∘ₗ
        blockMerge D.a d g) fun x ↦ ?_) _).symm
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply]
    rw [← legProd_mulSingle p y, ← map_mul, blockMerge_legProd, blockMerge_legProd,
      blockProd_mul_mulSingle _ _ _ fun q hq ↦ by simpa [hp] using hg p q hq, map_mul,
      legProd_mulSingle]
  · refine (LinearMap.congr_fun (linearMap_ext_legProd
      (F := blockMerge D.a d g ∘ₗ LinearMap.mulLeft (PowerSeries k)
        (rootPlace D.a d (singleLeg p) (rootAntipode h y)))
      (G := LinearMap.mulLeft (PowerSeries k)
          (rootPlace D.a d (singleLeg (g p)) (rootAntipode h y)) ∘ₗ
        blockMerge D.a d g) fun x ↦ ?_) _).symm
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← legProd_mulSingle p, ← map_mul, blockMerge_legProd, blockMerge_legProd,
      blockProd_mulSingle_mul _ _ _ fun q hq ↦ by simpa [hp] using hg p q hq, map_mul,
      legProd_mulSingle]

omit [Fintype I] [DecidableEq I] in
/-- A join passes elements off both of its legs. -/
theorem rootJoin_mul_left {p q : Fin N} (hpq : p ≠ q) (up : Bool) {S : Finset (Fin N)}
    {y : RootPower D.a d N} (hy : y ∈ legSupp D.a d S) (hp : p ∉ S) (hq : q ∉ S)
    (z : RootPower D.a d N) :
    rootJoin D.a d up p q (y * z) = y * rootJoin D.a d up p q z := by
  cases up
  · simp [rootJoin, rootMerge_mul_left z hpq hy hq]
  · simp [rootJoin, rootMerge_mul_left _ hpq hy hq, rootMerge_mul_left z hpq.symm hy hp]

/-- The truncated values of the calculus on the pieces converge to the value of an element on the
positions. -/
def HasPieceValue (sd : Fin m → Bool) (g : Fin m → Fin n) (π : Fin n ↪ Fin N)
    (V : RootPower D.a d m) (W : ℕ → ⨂[k] _ : Fin n, TensorAlgebra k (Polynomial (Free I k))) :
    Prop :=
  ∀ J, rootTensorValue D.a d N (placeWords k _ π (W J)) - pieceValue h sd g π V ∈
    powerMultiples D.a d N (2 * J)

/-- A twisted leg placed in a position is the antipode of the placed leg. -/
theorem rootLeg_strandTwist (c : Fin N) (up : Bool) (u : PowerSeries (Free I k)) :
    rootLeg D.a d c (mk D.a d (strandTwist d up u)) =
      rootPlace D.a d (singleLeg c) (if up then rootAntipode h (rootLeg D.a d 0 (mk D.a d u))
        else rootLeg D.a d 0 (mk D.a d u)) := by
  cases up
  · rw [if_neg (by simp), rootPlace_rootLeg]
    rfl
  · rw [if_pos rfl, rootAntipode, LinearMap.flip_apply, AlgHom.toLinearMap_apply,
      legAction_rootLeg_right h _ (i := (0 : Fin 1)) rfl, one_mul, rootPlace_rootLeg]
    rfl

variable {h} {sd : Fin m → Bool} {g : Fin m → Fin n} {π : Fin n ↪ Fin N} {V : RootPower D.a d m}
  {W : ℕ → ⨂[k] _ : Fin n, TensorAlgebra k (Polynomial (Free I k))}

/-- The two legs of a crossing multiply the element on the positions on the right. -/
theorem HasPieceValue.putLegs (hW : HasPieceValue h sd g π V W) (hg : IsExtremal sd g)
    {p q : Fin m} (hpq : p ≠ q) {c c' : Fin N} (hc : ∀ l, π l ≠ c) (hc' : ∀ l, π l ≠ c')
    (hcc : c ≠ c') (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    HasPieceValue h sd g π
      (V * rootPlace D.a d (pairLeg hpq) (rootMk D.a d 2 (HAdic.squareParameter (k := k) u)))
      fun J ↦ BeadCalculus.putLegs k (legTrunc d J) (g p) (g q) (sd p) (sd q) (pairTrunc J u)
        (W J) := by
  intro J
  set J' := rootTensorValue D.a d N (placeWords k _ π (W J)) with hJ'
  set Φ : RootPower D.a d m →ₗ[PowerSeries k] RootPower D.a d N :=
    pieceValue h sd g π ∘ₗ LinearMap.mulLeft (PowerSeries k) V with hΦ
  have hpres : ∀ {y}, y ∈ powerMultiples D.a d m (2 * J) →
      Φ y ∈ powerMultiples D.a d N (2 * J) := fun hy ↦ by
    obtain ⟨z, rfl⟩ := mem_powerMultiples.1 hy
    exact mem_powerMultiples.2 ⟨Φ z, (map_smul Φ _ z).symm⟩
  have key : ∀ z : Polynomial (Free I k) ⊗[k] Polynomial (Free I k),
      rootJoin D.a d (sd p) (π (g p)) c (rootJoin D.a d (sd q) (π (g q)) c'
          (rootTensorValue D.a d N (pairWord k _ (legTrunc d J) c c' (sd p) (sd q) z) * J')) -
        Φ (rootPlace D.a d (pairLeg hpq)
          (rootMk D.a d 2 (HAdic.squareParameter (k := k) (pairSeries z)))) ∈
      powerMultiples D.a d N (2 * J) := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, add_mul]
      rw [add_sub_add_comm]
      exact add_mem hx hy
    | tmul x y =>
      set a := rootLeg D.a d (0 : Fin 1) (mk D.a d (x : PowerSeries (Free I k)))
      set b := rootLeg D.a d (0 : Fin 1) (mk D.a d (y : PowerSeries (Free I k)))
      have hleg : ∀ (bo : Bool) (z : Polynomial (Free I k)), ∀ l < J,
          coeff l (wordSeries (legTrunc d J bo z)) =
            coeff l (strandTwist d bo (z : PowerSeries (Free I k))) := fun bo z l hl ↦ by
        cases bo
        · simp [legTrunc, strandTwist]
        · simp only [legTrunc, LinearMap.comp_apply, if_true, wordSeries_ι, strandTwist,
            antipodeLinear_apply]
          exact coeff_antipodeTrunc d z hl
      have hstep : rootJoin D.a d (sd p) (π (g p)) c (rootJoin D.a d (sd q) (π (g q)) c'
          (rootPlace D.a d (singleLeg c) (if sd p then rootAntipode h a else a) *
            rootPlace D.a d (singleLeg c') (if sd q then rootAntipode h b else b) *
              pieceValue h sd g π V)) =
          pieceValue h sd g π (V * rootPlace D.a d (singleLeg q) b *
            rootPlace D.a d (singleLeg p) a) := by
        rw [mul_assoc, rootJoin_mul_left (hc' _) (sd q) (rootPlace_mem_legSupp _ _)
          (by simp [singleLeg, hc]) (by simp [singleLeg, hcc.symm]),
          rootJoin_pieceValue h hg π hc', rootJoin_pieceValue h hg π hc]
      have hplace : rootPlace D.a d (pairLeg hpq) (rootMk D.a d 2
          (HAdic.squareParameter (k := k) (pairSeries (x ⊗ₜ[k] y)))) =
          rootPlace D.a d (singleLeg q) b * rootPlace D.a d (singleLeg p) a := by
        rw [pairSeries_tmul, map_mul, map_mul, ← rootLeg_mk, ← rootLeg_mk, map_mul,
          rootPlace_rootLeg, rootPlace_rootLeg, pairLeg_zero, pairLeg_one,
          (commute_rootPlace (σ := singleLeg q) (τ := singleLeg p) hpq.symm b a).eq]
        simp only [a, b, rootPlace_rootLeg]
        rfl
      simp only [hΦ, LinearMap.comp_apply, LinearMap.mulLeft_apply, hplace, ← mul_assoc, ← hstep]
      rw [← map_sub, ← map_sub]
      refine rootJoin_mem_powerMultiples (hc _) _ (rootJoin_mem_powerMultiples (hc' _) _ ?_)
      refine sub_mem_powerMultiples_mul ?_ (hW J)
      simp only [pairWord, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, LinearMap.mul_apply']
      rw [map_mul, rootTensorValue_inLeg_letters, rootTensorValue_inLeg_letters]
      simp only [a, b, ← rootLeg_strandTwist h]
      exact sub_mem_powerMultiples_mul (rootLeg_sub_mem c (hleg _ x))
        (rootLeg_sub_mem c' (hleg _ y))
  have h₁ := add_mem (key (pairTrunc J u)) (hpres (rootPlace_mem_powerMultiples (pairLeg hpq)
    (rootMk_squareParameter_sub_mem (a := D.a) (d := d) (v := u)
      fun l hl ↦ coeff_pairSeries_pairTrunc u hl)))
  simp only [map_sub, sub_add_sub_cancel] at h₁
  rw [placeWords_putLegs π (g p) (g q) hc hc' hcc, ← rootJoin_rootTensorValue (hc _),
    ← rootJoin_rootTensorValue (hc' _), map_mul]
  exact h₁

/-- Merging two pieces one of which lies before the other. -/
theorem rootMerge_pieceValue {n' : ℕ} (g' : Fin m → Fin n') (π' : Fin n' ↪ Fin N) {i j : Fin n}
    (hij : i ≠ j) (he : ∀ p, π' (g' p) = if g p = j then π i else π (g p))
    (hcover : ∀ a, a ≠ j → π a ∈ Set.range π') (hπ' : π j ∉ Set.range π')
    (hsub : Set.range π' ⊆ Set.range π) (hlt : ∀ p q, g p = i → g q = j → p < q) :
    rootMerge D.a d (π i) (π j) (pieceValue h sd g π V) = pieceValue h sd g' π' V := by
  simp only [pieceValue, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  refine LinearMap.congr_fun (linearMap_ext_legProd
    (F := rootMergeLinear (π.injective.ne hij) ∘ₗ (rootPlace D.a d π).toLinearMap ∘ₗ
      blockMerge D.a d g)
    (G := (rootPlace D.a d π').toLinearMap ∘ₗ blockMerge D.a d g') fun x ↦ ?_) (sideValue h sd V)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, rootMergeLinear_apply,
    blockMerge_legProd, rootPlace_legProd, rootMerge_legProd (π.injective.ne hij)]
  exact congrArg _ (mergeFactors_blockProd g g' hij π π' he hcover hπ' hsub hlt x)

/-- A maximum with no bead over two pieces, the left one first. -/
theorem HasPieceValue.joinPieces {n : ℕ} {g : Fin m → Fin (n + 1)} {π : Fin (n + 1) ↪ Fin N}
    {W : ℕ → ⨂[k] _ : Fin (n + 1), TensorAlgebra k (Polynomial (Free I k))}
    (hW : HasPieceValue h sd g π V W) (i j : Fin (n + 1)) (hij : i ≠ j)
    (hlt : ∀ p q, g p = i → g q = j → p < q) :
    HasPieceValue h sd (fun p ↦ SlicedTangle.StrandTrace.absorb i j hij (g p))
      ((Fin.succAboveEmb j).trans π) V
      fun J ↦ BeadCalculus.joinPieces k i j hij false 1 (W J) := by
  intro J
  rw [placeWords_joinPieces π _ i j hij (fun l ↦ rfl), ← rootJoin_rootTensorValue
    (π.injective.ne hij), map_one, map_one, one_mul,
    ← rootMerge_pieceValue (g := g) (π := π) (fun p ↦ SlicedTangle.StrandTrace.absorb i j hij (g p))
      ((Fin.succAboveEmb j).trans π) hij ?_ ?_ ?_ ?_ hlt,
    show rootMerge D.a d (π i) (π j) = rootJoin D.a d false (π i) (π j) by simp [rootJoin],
    ← map_sub]
  · exact rootJoin_mem_powerMultiples (π.injective.ne hij) false (hW J)
  · intro p
    change π (j.succAbove (SlicedTangle.StrandTrace.absorb i j hij (g p))) = _
    rw [SlicedTangle.succAbove_absorb, apply_ite π]
  · intro a ha
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha
    exact ⟨b, rfl⟩
  · rintro ⟨b, hb⟩
    exact Fin.succAbove_ne j b (π.injective hb)
  · rintro _ ⟨b, rfl⟩
    exact ⟨_, rfl⟩

variable (h) in
/-- The caps of the pairs of a tensor over the legs. -/
theorem capPairs_legProd (x : Fin (m * 2) → RootPower D.a d 1) :
    capPairs h (legProd D.a d (m * 2) x) = legProd D.a d m fun a ↦
      x ⟨(a : ℕ) * 2, by omega⟩ * rootAntipode h (x ⟨(a : ℕ) * 2 + 1, by omega⟩) := by
  have key : ∀ L : List (Fin (m * 2)), L.Nodup →
      capPairs h (L.map fun i ↦ rootPlace D.a d (singleLeg i) (x i)).prod =
        legProd D.a d m fun a ↦
          (if ⟨(a : ℕ) * 2, by omega⟩ ∈ L then x ⟨(a : ℕ) * 2, by omega⟩ else 1) *
            if (⟨(a : ℕ) * 2 + 1, by omega⟩ : Fin (m * 2)) ∈ L
              then rootAntipode h (x ⟨(a : ℕ) * 2 + 1, by omega⟩) else 1 := by
    intro L hL
    induction L with
    | nil => simp [capPairs, ← Pi.one_def]
    | cons i L ih =>
      rw [List.map_cons, List.prod_cons, capPairs_mul, ih (List.nodup_cons.1 hL).2]
      by_cases hi : (i : ℕ) % 2 = 1
      · rw [legAction_singleLeg_right h _ (show decide ((i : ℕ) % 2 = 1) = true by simpa using hi),
          ← legProd_mulSingle, ← map_mul]
        refine congrArg _ (funext fun a ↦ ?_)
        have h₀ : (⟨(a : ℕ) * 2, by omega⟩ : Fin (m * 2)) ≠ i := fun e ↦ by
          simp [← e] at hi
        by_cases ha : i = ⟨(a : ℕ) * 2 + 1, by omega⟩
        · have e : (⟨(i : ℕ) / 2, by omega⟩ : Fin m) = a := Fin.ext (by simp [ha]; omega)
          simp [← ha, (List.nodup_cons.1 hL).1, h₀, e]
        · have e : a ≠ (⟨(i : ℕ) / 2, by omega⟩ : Fin m) := fun e ↦
            ha (Fin.ext (by simp [e]; omega))
          simp [h₀, Ne.symm ha, e]
      · rw [legAction_singleLeg_left h _ (show decide ((i : ℕ) % 2 = 1) = false by simpa using hi),
          ← legProd_mulSingle, ← map_mul]
        refine congrArg _ (funext fun a ↦ ?_)
        have h₀ : (⟨(a : ℕ) * 2 + 1, by omega⟩ : Fin (m * 2)) ≠ i := fun e ↦ by
          simp [← e] at hi
        by_cases ha : i = ⟨(a : ℕ) * 2, by omega⟩
        · have e : (⟨(i : ℕ) / 2, by omega⟩ : Fin m) = a := Fin.ext (by simp [ha])
          simp [← ha, (List.nodup_cons.1 hL).1, h₀, e]
        · have e : a ≠ (⟨(i : ℕ) / 2, by omega⟩ : Fin m) := fun e ↦
            ha (Fin.ext (by simp [e]; omega))
          simp [h₀, Ne.symm ha, e]
  simpa [legProd_apply, List.ofFn_eq_map] using key _ (List.nodup_finRange _)

/-- After maxima over all the pairs, the value is the block product of their caps. -/
theorem pieceValue_pairs {M n' : ℕ} (f : Fin M → Fin n) (e : Fin n ≃ Fin n')
    {g : Fin (M * 2) → Fin n'} (π : Fin n' ↪ Fin N)
    (hg : ∀ p, g p = e (f ⟨(p : ℕ) / 2, by omega⟩)) (V : RootPower D.a d (M * 2)) :
    pieceValue h (fun p ↦ decide ((p : ℕ) % 2 = 1)) g π V =
      rootPlace D.a d (e.toEmbedding.trans π) (blockMerge D.a d f (capPairs h V)) := by
  refine LinearMap.congr_fun (linearMap_ext_legProd
    (F := pieceValue h (fun p ↦ decide ((p : ℕ) % 2 = 1)) g π)
    (G := (rootPlace D.a d (e.toEmbedding.trans π)).toLinearMap ∘ₗ blockMerge D.a d f ∘ₗ
      capPairs h) fun x ↦ ?_) V
  simp only [pieceValue, LinearMap.comp_apply, AlgHom.toLinearMap_apply, sideValue_legProd,
    capPairs_legProd, blockMerge_legProd]
  rw [← rootPlace_rootPlace, rootPlace_legProd e.toEmbedding]
  refine congrArg _ (congrArg _ (funext fun a ↦ ?_))
  obtain ⟨b, rfl⟩ := e.surjective a
  have hb : extend e.toEmbedding (blockProd f fun a ↦ x ⟨(a : ℕ) * 2, by omega⟩ *
      rootAntipode h (x ⟨(a : ℕ) * 2 + 1, by omega⟩)) 1 (e b) =
      blockProd f (fun a ↦ x ⟨(a : ℕ) * 2, by omega⟩ *
        rootAntipode h (x ⟨(a : ℕ) * 2 + 1, by omega⟩)) b :=
    e.toEmbedding.injective.extend_apply _ _ b
  rw [hb]
  have hf := congrFun (blockProd_comp_pairs f fun p : Fin (M * 2) ↦
    if decide ((p : ℕ) % 2 = 1) then rootAntipode h (x p) else x p) b
  simp only [blockProd, hg, e.injective.eq_iff] at hf ⊢
  refine hf.trans ?_
  simp

end Canon.FormalQuantumGroup

end
