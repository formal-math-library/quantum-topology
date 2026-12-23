/-
Tests for knot invariants as invariants of pure braids.
-/
import Canon.Lemmas.Braid.CommutatorClosure
import Canon.Lemmas.Braid.GammaGroup.CycleBraid
import Canon.Lemmas.Vassiliev.Fundamental.BraidValue
import Canon.Published3.Braid.ClosureExtension

/-!
# Tests for `Published3.Braid.closureExtension`

* The map `S`: its value at a pure braid is the type of every short-circuit closure of the braid, it
  does not change when two straight strands are added, and every knot type is a value.
* On a multiple of a pure braid the extension is the multiple of the value of the invariant at the
  short-circuit closure.
* Values: the trivial braid gives the value at the unknot, and a constant invariant is constant on
  the pure braids on any odd number of strands; on three strands the commutator of two full twists
  gives the value at a knotted knot.
* The knot invariant is determined by the invariant of pure braids.
* Singular braids: if the knot invariant is a Vassiliev invariant of order at most `d`, so is the
  invariant of pure braids.
-/

namespace Published3.Braid.ClosureExtensionSanity

open scoped Manifold
open _root_.Braid _root_.Braid.IsShortCircuitClosure Knot

variable {A : Type*} [AddCommGroup A] (v : KnotType → A)

/-! ### The map `S` -/

/-- The value of `S` is the type of exactly the short-circuit closures. -/
theorem isShortCircuitClosure_iff (x : InfinitePureBraidGroup)
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsShortCircuitClosure x K ↔ shortCircuitMap x = K.knotType :=
  ((existsUnique_knotType x).exists.choose_spec K).trans eq_comm

/-- Two straight strands added on the right do not change the knot. -/
theorem shortCircuitMap_stabilise (k : ℕ) (β : ↥(PureBraidGroup (2 * k + 1))) :
    shortCircuitMap (.of (k + 1) (InfinitePureBraidGroup.stabilise k β)) =
      shortCircuitMap (.of k β) := by
  have h : InfinitePureBraidGroup.stabiliseLE (Nat.le_succ k) β =
      InfinitePureBraidGroup.stabilise k β := by
    rw [InfinitePureBraidGroup.stabiliseLE_step le_rfl, InfinitePureBraidGroup.stabiliseLE_self]
  rw [← h, InfinitePureBraidGroup.of_apply_stabiliseLE]

/-- Every knot type is the short-circuit closure of a pure braid. -/
theorem shortCircuitMap_surjective : Function.Surjective shortCircuitMap := by
  intro T
  obtain ⟨K, rfl⟩ := Link.knotType_surjective T
  obtain ⟨n, β, hβ⟩ := Vassiliev.exists_isClosure_knot K
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 :=
    ⟨n - 1, by have := Vassiliev.one_le_of_isClosure hβ; omega⟩
  obtain ⟨c, ι, hc, hS⟩ := exists_cycle_hom_isShortCircuitClosure
  obtain ⟨a, q, hq, hab⟩ := exists_conj_eq_pure_mul hβ (hc k)
  exact ⟨_, (isShortCircuitClosure_iff _ K).1 (hS k ⟨q, hq⟩ K (hab ▸ hβ.conj a))⟩

/-! ### Values -/

/-- On a multiple of a pure braid, for any short-circuit closure of the braid. -/
theorem closureExtension_single {x : InfinitePureBraidGroup}
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsShortCircuitClosure x K) (c : ℤ) :
    closureExtension v (MonoidAlgebra.single x c) = c • v K.knotType := by
  simp [closureExtension, (isShortCircuitClosure_iff x K).1 h]

/-- The trivial word on any odd number of strands does not move the strands. -/
theorem mk_nil_mem (k : ℕ) :
    BraidGroup.mk (2 * k + 1) (FreeGroup.mk []) ∈ PureBraidGroup (2 * k + 1) := by
  rw [← FreeGroup.one_eq_mk, map_one]
  exact one_mem _

/-- At the trivial braid: its short-circuit closure is the unknot. -/
theorem closureExtension_one (v : KnotType → ℤ) : closureExtension v 1 = v KnotType.unknot := by
  have h : IsShortCircuitClosure 1 unknot :=
    ⟨0, [], mk_nil_mem 0,
      (congrArg (InfinitePureBraidGroup.of 0) (Subtype.ext (map_one _))).trans (map_one _),
      _, ShortCircuitWitness.dKnot_isotopic_unknot, ShortCircuitWitness.inPosition_dKnot⟩
  rw [MonoidAlgebra.one_def, closureExtension_single v h, one_smul, knotType_unknot]

/-- The closure of every pure braid is a knot, so that a constant invariant has the same value on
all pure braids, on any odd number of strands. -/
theorem closureExtension_const (a : ℤ) (k : ℕ) (β : ↥(PureBraidGroup (2 * k + 1))) :
    closureExtension (fun _ => a) (MonoidAlgebra.of ℤ _ (.of k β)) = a := by
  obtain ⟨K, hK⟩ := exists_isShortCircuitClosure (.of k β)
  rw [MonoidAlgebra.of_apply, closureExtension_single _ hK, one_smul]

/-- The knot invariant is determined by the invariant of pure braids. -/
theorem closureExtension_injective :
    Function.Injective (closureExtension : (KnotType → A) → MonoidAlgebra ℤ _ →+ A) := by
  intro v w h
  funext T
  obtain ⟨x, rfl⟩ := shortCircuitMap_surjective T
  have h1 := DFunLike.congr_fun h (MonoidAlgebra.single x 1)
  simpa [closureExtension] using h1

/-- The commutator of the full twists of the first two and of the last two of three strands is a
pure braid. -/
theorem mk_word_mem : BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk (CommutatorClosure.word 3 le_rfl)) ∈
    PureBraidGroup (2 * 1 + 1) := by
  rw [PureBraidGroup.mem_iff, ← inv_eq_one, ← strandPerm_eq_toPerm_inv]
  exact CommutatorClosure.strandPerm_word 3 le_rfl

open Classical in
/-- **A knotted value.**  The invariant that is `1` on the unknot and `0` on all other knots is `0`
on the pure braid on three strands that is the commutator of two full twists. -/
theorem closureExtension_commutator :
    closureExtension (fun T => if T = KnotType.unknot then (1 : ℤ) else 0)
      (MonoidAlgebra.of ℤ _ (.of 1 ⟨_, mk_word_mem⟩)) = 0 := by
  have hw := CommutatorClosure.strandPerm_word 3 le_rfl
  have h : InPosition (k := 1) (CommutatorClosure.word 3 le_rfl) (Serpentine.serpentine _ hw) := by
    refine ⟨Serpentine.serpentine_carrier_inter_braidBox _ hw, ?_, ?_, ?_, ?_⟩
    · intro p hp hbox
      obtain ⟨i, t, rfl⟩ := Link.mem_carrier.1 hp
      exact Serpentine.curve_apply_one_of_notMem hw hbox
    · intro j hj
      obtain rfl : j = 0 := by omega
      simpa [RunsOutside] using Serpentine.serpentine_arc_top _ hw
    · intro j hj
      obtain rfl : j = 0 := by omega
      simpa [RunsOutside] using Serpentine.serpentine_arc_bottom _ hw
    · simpa [RunsOutside] using Serpentine.serpentine_arc_back _ hw
  rw [MonoidAlgebra.of_apply, closureExtension_single _ ⟨1, _, mk_word_mem, rfl, _, .refl _, h⟩,
    ← knotType_unknot, if_neg, smul_zero]
  exact fun e => CommutatorClosure.not_isotopic_serpentine_unknot hw (Link.knotType_eq_iff.1 e)

/-! ### Singular braids -/

/-- **The order.**  If the knot invariant `v` is a Vassiliev invariant of order at most `d`, then the
invariant of pure braids is a Vassiliev invariant of order at most `d` on every odd number of
strands. -/
theorem isVassilievOn_closureExtension {d : ℕ}
    (hv : Link.IsVassilievOfOrderLE d fun K :
      Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 => v K.knotType)
    {k : ℕ} {f : BraidGroup (2 * k + 1) → A}
    (hf : ∀ β : ↥(PureBraidGroup (2 * k + 1)),
      f β = closureExtension v (MonoidAlgebra.of ℤ _ (.of k β))) :
    IsVassilievOn 1 d f := by
  obtain ⟨K, hK⟩ := exists_inPosition [] (mk_nil_mem k)
  refine MarkedWord.isVassilievOn_one_of_altSum_eq_zero f fun m w hw hp hd => ?_
  rw [← MarkedWord.altSum_curveVal_wordCurve_eq_zero hv hK.1 hw (hp.trans strandPerm_nil.symm) hd]
  refine MarkedWord.altSum_congr fun ε => ?_
  have hε : strandPerm (w.resolve ε) = 1 := by rw [MarkedWord.strandPerm_resolve, hp]
  have hε' : BraidGroup.mk (2 * k + 1) (FreeGroup.mk (w.resolve ε)) ∈
      PureBraidGroup (2 * k + 1) := by
    rw [PureBraidGroup.mem_iff, ← inv_eq_one, ← strandPerm_eq_toPerm_inv, hε]
  have hemb := BoxFamily.isEmbCurve_wordCurve hK.1 (hε.trans strandPerm_nil.symm)
  have hpos := (hK.of_wordCurve strandPerm_nil hε
    fun t => Vassiliev.IsEmbCurve.link_apply hemb 0 t).1
  rw [Vassiliev.curveVal_of_isEmbCurve _ hemb, hf ⟨_, hε'⟩, MonoidAlgebra.of_apply,
    closureExtension_single v ⟨k, _, hε', rfl, _, .refl _, hpos⟩, one_smul]

end Published3.Braid.ClosureExtensionSanity
