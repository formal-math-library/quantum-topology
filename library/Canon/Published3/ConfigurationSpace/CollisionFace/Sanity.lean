import Canon.Published3.ConfigurationSpace.CollisionFace
import Canon.Published3.ConfigurationSpace.OpenDiagonal
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tests for the faces of the compactified configuration space

* A face is determined by its diagonal.  Every face occurs: there are configurations of distinct
  points of which just the ones in the face come together, and their limit lies on the diagonal of
  this face and on those of the faces in which fewer points come together.
* The diagonal of the principal face of `v` and `w` is given by `x v = x w`, the one of the
  anomalous face by the equality of all points, and the one of an infinite face by some of the
  points being `∞`; these equations characterise the three kinds of faces.
* Two points have four faces: three infinite ones and the one where they meet, which is anomalous.
* Four points have fifteen infinite faces, six principal faces and one anomalous face, among
  twenty-six faces.
-/

namespace Published3.CollisionFaceSanity

open Filter
open scoped Topology

variable {V M : Type*}

/-- The configuration in which the point `i`, which may be `∞`, is apart from all others. -/
private theorem exists_apart [Nontrivial M] (p : M) (i : Option V) :
    ∃ x : V → M, ∀ j k : Option V, (j.elim p x = k.elim p x ↔ (j = i ↔ k = i)) := by
  classical
  obtain ⟨c, hc⟩ := exists_ne p
  obtain _ | v := i
  · refine ⟨fun _ => c, ?_⟩
    rintro (_ | j) (_ | k) <;> simp [hc, hc.symm]
  · refine ⟨fun w => if w = v then c else p, ?_⟩
    rintro (_ | j) (_ | k)
    · simp
    · by_cases h : k = v <;> simp [h, hc.symm]
    · by_cases h : j = v <;> simp [h, hc]
    · by_cases h : j = v <;> by_cases h' : k = v <;> simp [h, h', hc, hc.symm]

/-- The diagonal of one face contains the diagonal of another one exactly if fewer points come
together. -/
theorem diagonal_subset_iff [Nontrivial M] (p : M) {F G : CollisionFace V} :
    F.diagonal p ⊆ G.diagonal p ↔ G.colliding ⊆ F.colliding := by
  refine ⟨fun h i hi => ?_, fun h x hx i hi j hj => hx i (h hi) j (h hj)⟩
  by_contra hiF
  obtain ⟨x, hx⟩ := exists_apart p i
  obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne G.one_lt_card i
  have hxF : x ∈ F.diagonal p := fun k hk l hl => (hx k l).2
    ⟨fun h' => absurd (h' ▸ hk) hiF, fun h' => absurd (h' ▸ hl) hiF⟩
  exact hji (((hx i j).1 (h hxF i hi j hj)).1 rfl)

/-- A face is determined by its diagonal. -/
theorem diagonal_injective [Nontrivial M] (p : M) :
    Function.Injective fun F : CollisionFace V => F.diagonal p := fun _ _ h =>
  CollisionFace.ext (subset_antisymm ((diagonal_subset_iff p).1 h.ge)
    ((diagonal_subset_iff p).1 h.le))

/-- If just the points of the face `F` coincide in a family, then it lies on the diagonal of `F` and
on those of the faces in which fewer points come together. -/
theorem mem_diagonal_iff {p : M} {F G : CollisionFace V} {c : V → M}
    (h : IsOnOpenDiagonal (F.colliding : Set (Option V)) fun i => i.elim p c) :
    c ∈ G.diagonal p ↔ G.colliding ⊆ F.colliding := by
  refine ⟨fun hc i hi => ?_, fun hGF i hi j hj => (h i j).2 (.inr ⟨hGF hi, hGF hj⟩)⟩
  obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne G.one_lt_card i
  exact (((h i j).1 (hc i hi j hj)).resolve_left hji.symm).1

/-- Every face occurs on a line with the marked point `p`: there are configurations of distinct
points other than `p` of which just those of the face come together, or tend to `p`. -/
theorem exists_configurations [Finite V] (F : CollisionFace V) (p : ℝ) :
    ∃ (x : ℝ → V → ℝ) (c : V → ℝ),
      (∀ᶠ t in 𝓝[>] 0, Function.Injective fun i : Option V => i.elim p (x t)) ∧
      (∀ v, Tendsto (fun t => x t v) (𝓝[>] 0) (𝓝 (c v))) ∧
      IsOnOpenDiagonal (F.colliding : Set (Option V)) fun i => i.elim p c := by
  classical
  cases nonempty_fintype V
  -- places `a i` of the points, with `a none = p`, and a point `i₀` of the face, `∞` if possible
  obtain ⟨a, ha, hp⟩ : ∃ a : Option V → ℝ, Function.Injective a ∧ a none = p := by
    let e := Fintype.equivFin (Option V)
    refine ⟨fun i => p + (e i - e none : ℝ), fun i j h => e.injective (Fin.ext ?_), by simp⟩
    simpa using h
  obtain ⟨i₀, hi₀, hn⟩ : ∃ i₀ ∈ F.colliding, none ∈ F.colliding → i₀ = none := by
    by_cases h : none ∈ F.colliding
    · exact ⟨none, h, fun _ => rfl⟩
    · obtain ⟨i, hi⟩ := Finset.card_pos.1 (pos_of_gt F.one_lt_card)
      exact ⟨i, hi, fun h' => absurd h' h⟩
  let y (t : ℝ) (i : Option V) : ℝ := if i ∈ F.colliding then a i₀ + t * (a i - a i₀) else a i
  have hy (t : ℝ) (i : Option V) : i.elim p (fun v => y t (some v)) = y t i := by
    obtain _ | v := i
    · by_cases h : none ∈ F.colliding
      · simp [y, hn h, hp]
      · simp [y, h, hp]
    · rfl
  have hlim (i : Option V) : Tendsto (fun t => y t i) (𝓝[>] 0) (𝓝 (y 0 i)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto ?_ 0)
    simp only [y]
    split_ifs <;> fun_prop
  have hopen (i j : Option V) : y 0 i = y 0 j ↔ i = j ∨ i ∈ F.colliding ∧ j ∈ F.colliding := by
    by_cases hi : i ∈ F.colliding <;> by_cases hj : j ∈ F.colliding <;>
      simp [y, hi, hj, ha.eq_iff]
    · exact ⟨fun h => absurd (h ▸ hi₀) hj, fun h => absurd (h ▸ hi) hj⟩
    · exact ⟨fun h => absurd (h ▸ hi₀) hi, fun h => absurd (h ▸ hj) hi⟩
  refine ⟨fun t v => y t (some v), fun v => y 0 (some v), ?_, fun v => hlim _, fun i j => ?_⟩
  · have h (i j : Option V) : ∀ᶠ t in 𝓝[>] (0 : ℝ), y t i = y t j → i = j := by
      by_cases hij : i ∈ F.colliding ∧ j ∈ F.colliding
      · filter_upwards [self_mem_nhdsWithin] with t ht h
        simpa [y, hij.1, hij.2, (Set.mem_Ioi.1 ht).ne', ha.eq_iff] using h
      · by_cases h : i = j
        · exact .of_forall fun _ _ => h
        · have h0 : y 0 i ≠ y 0 j := fun h' => ((hopen i j).1 h').elim h hij
          filter_upwards [((hlim i).prodMk_nhds (hlim j)).eventually
            (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds h0)] with t ht h'
          exact absurd h' ht
    filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => h i j] with t ht i j hij
    refine ht i j ?_
    simpa only [hy] using hij
  · simp only [hy]
    exact hopen i j

/-- The diagonal of a principal face is given by the coincidence of the two points. -/
theorem isPrincipal_iff [Nontrivial M] (p : M) {F : CollisionFace V} {v w : V} (hvw : v ≠ w) :
    F.IsPrincipal v w ↔ F.diagonal p = {x | x v = x w} := by
  classical
  let G : CollisionFace V := ⟨{some v, some w}, by simp [hvw]⟩
  have hG : G.diagonal p = {x | x v = x w} := by
    ext x
    constructor
    · exact fun h => h (some v) (by simp [G]) (some w) (by simp [G])
    · intro (h : x v = x w) i hi j hj
      simp only [G, Finset.mem_insert, Finset.mem_singleton] at hi hj
      obtain rfl | rfl := hi <;> obtain rfl | rfl := hj <;> simp [h]
  rw [← hG, (diagonal_injective p).eq_iff (a := F) (b := G)]
  constructor
  · exact fun h => CollisionFace.ext (Finset.ext fun i => (h i).trans (by simp [G]))
  · rintro rfl i
    simp [G]

/-- The diagonal of the anomalous face is given by the coincidence of all the points. -/
theorem isAnomalous_iff [Nontrivial M] (p : M) {F : CollisionFace V} :
    F.IsAnomalous ↔ F.diagonal p = {x | ∀ v w, x v = x w} := by
  classical
  constructor
  · intro h
    ext x
    constructor
    · exact fun hx v w => hx (some v) ((h _).2 (by simp)) (some w) ((h _).2 (by simp))
    · intro hx i hi j hj
      obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 ((h i).1 hi)
      obtain ⟨w, rfl⟩ := Option.ne_none_iff_exists'.1 ((h j).1 hj)
      exact hx v w
  · intro h
    have hn : none ∉ F.colliding := fun hn => by
      obtain ⟨j, hj, hjn⟩ := Finset.exists_mem_ne F.one_lt_card none
      obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 hjn
      obtain ⟨c, hc⟩ := exists_ne p
      have hx : (fun _ => c) ∈ F.diagonal p := h ▸ fun _ _ => rfl
      exact hc (hx (some v) hj none hn)
    refine fun i => ⟨fun hi h' => hn (h' ▸ hi), fun hi => ?_⟩
    by_contra hiF
    obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 hi
    obtain ⟨x, hx⟩ := exists_apart p (some v)
    have hxF : x ∈ F.diagonal p := fun k hk l hl => (hx k l).2
      ⟨fun h' => absurd (h' ▸ hk) hiF, fun h' => absurd (h' ▸ hl) hiF⟩
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (pos_of_gt F.one_lt_card)
    obtain ⟨w, rfl⟩ := Option.ne_none_iff_exists'.1 fun h' => hn (h' ▸ hj)
    rw [h] at hxF
    exact hiF (((hx (some v) (some w)).1 (hxF v w)).1 rfl ▸ hj)

/-- The diagonal of an infinite face is given by some of the points being `∞`. -/
theorem isInfinite_iff [Nontrivial M] (p : M) {F : CollisionFace V} :
    F.IsInfinite ↔ ∃ A : Set V, A.Nonempty ∧ F.diagonal p = {x | ∀ v ∈ A, x v = p} := by
  constructor
  · intro h
    obtain ⟨j, hj, hjn⟩ := Finset.exists_mem_ne F.one_lt_card none
    obtain ⟨w, rfl⟩ := Option.ne_none_iff_exists'.1 hjn
    refine ⟨{v | some v ∈ F.colliding}, ⟨w, hj⟩, Set.ext fun x =>
      ⟨fun hx v hv => hx (some v) hv none h, fun hx => ?_⟩⟩
    have hx' : ∀ i ∈ F.colliding, i.elim p x = p := by
      rintro (_ | v) hv
      · rfl
      · exact hx v hv
    exact fun i hi j hj => (hx' i hi).trans (hx' j hj).symm
  · rintro ⟨A, ⟨v, hv⟩, h⟩
    by_contra hn
    obtain ⟨c, hc⟩ := exists_ne p
    have hx : (fun _ => c) ∈ F.diagonal p := by
      rintro (_ | i) hi (_ | j) hj
      · rfl
      · exact absurd hi hn
      · exact absurd hj hn
      · rfl
    rw [h] at hx
    exact hc (hx v hv)

/-- The number of faces with a property that can be decided from the set of colliding points. -/
private theorem card_eq {n : ℕ} (P : CollisionFace (Fin n) → Prop)
    (Q : Finset (Option (Fin n)) → Prop) [DecidablePred Q] (h : ∀ F, P F ↔ Q F.colliding) :
    Nat.card {F // P F} = (Finset.univ.filter fun A => 1 < A.card ∧ Q A).card := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun F => ⟨F.1.colliding, F.1.one_lt_card, (h F.1).1 F.2⟩
      invFun := fun A => ⟨⟨A.1, A.2.1⟩, (h _).2 A.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The compactified space of pairs has three infinite faces, and the one face where the two points
meet is anomalous. -/
theorem card_faces_two :
    Nat.card {F : CollisionFace (Fin 2) // F.IsInfinite} = 3 ∧
      ∃! F : CollisionFace (Fin 2), ¬ F.IsInfinite ∧ F.IsAnomalous ∧ F.IsPrincipal 0 1 := by
  refine ⟨(card_eq _ (none ∈ ·) fun _ => Iff.rfl).trans (by decide), ?_⟩
  refine ⟨⟨{some 0, some 1}, by decide⟩, ⟨by simp [CollisionFace.IsInfinite], ?_, ?_⟩, ?_⟩
  · unfold CollisionFace.IsAnomalous
    decide
  · unfold CollisionFace.IsPrincipal
    decide
  · rintro F ⟨-, -, h⟩
    exact CollisionFace.ext (Finset.ext fun i => by simpa using h i)

/-- Four points have fifteen infinite faces, six principal faces and one anomalous face, among
twenty-six faces. -/
theorem card_faces_four :
    Nat.card (CollisionFace (Fin 4)) = 26 ∧
      Nat.card {F : CollisionFace (Fin 4) // F.IsInfinite} = 15 ∧
      Nat.card {F : CollisionFace (Fin 4) // ∃ v w, F.IsPrincipal v w} = 6 ∧
      Nat.card {F : CollisionFace (Fin 4) // F.IsAnomalous} = 1 :=
  ⟨(Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial).symm).trans
      ((card_eq _ (fun _ => True) fun _ => Iff.rfl).trans (by decide)),
    (card_eq _ (none ∈ ·) fun _ => Iff.rfl).trans (by decide),
    (card_eq _ (fun A => ∃ v w, ∀ i, i ∈ A ↔ i = some v ∨ i = some w) fun _ => Iff.rfl).trans
      (by decide),
    (card_eq _ (fun A => ∀ i, i ∈ A ↔ i ≠ none) fun _ => Iff.rfl).trans (by decide)⟩

end Published3.CollisionFaceSanity
