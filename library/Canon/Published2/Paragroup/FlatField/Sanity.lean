import Canon.Published2.Paragroup.BiunitaryConnection.Sanity
import Canon.Published2.Paragroup.FlatField
import Canon.Published2.Paragroup.ProductConnection

/-!
# Tests of flat fields between connections

Flat fields can be composed and have adjoints, the unitary ones are the vertical gauges, and the
identity connection and the connection of the Dynkin diagram `A₃` are irreducible.
-/

namespace Published2.Paragroup.BiunitaryConnection.FlatFieldSanity

open scoped ComplexConjugate Matrix

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {K : WeightedGraph V} {L : WeightedGraph W} {α β γ : BiunitaryConnection K L}

/-- Example. The identity matrices form a flat field. -/
theorem one_mem_flatFields (α : BiunitaryConnection K L) : (fun _ _ => 1) ∈ α.flatFields α := by
  intro a b c d k m n l
  simp [Matrix.one_apply]

/-- Property. Flat fields can be composed. -/
theorem mul_mem_flatFields {S : ∀ v w, Matrix (γ.Edge v w) (β.Edge v w) ℂ}
    {T : ∀ v w, Matrix (β.Edge v w) (α.Edge v w) ℂ} (hS : S ∈ β.flatFields γ)
    (hT : T ∈ α.flatFields β) : (fun v w => S v w * T v w) ∈ α.flatFields γ := by
  intro a b c d k m n l
  calc ∑ m', (S a c * T a c) m m' * α.value k m' n l
      = ∑ j, S a c m j * ∑ m', T a c j m' * α.value k m' n l := by
        simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
    _ = ∑ i, (∑ j, S a c m j * β.value k j i l) * T b d i n := by
        simp only [hT k _ n l, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
    _ = ∑ n', γ.value k m n' l * (S b d * T b d) n' n := by
        simp only [hS k m _ l, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm

/-- Property. The adjoints of a flat field from `α` to `β` form a flat field from `β` to `α`. -/
theorem conjTranspose_mem_flatFields {T : ∀ v w, Matrix (β.Edge v w) (α.Edge v w) ℂ}
    (hT : T ∈ α.flatFields β) : (fun v w => (T v w)ᴴ) ∈ β.flatFields α := by
  intro b a d c k n m l
  let k' := k.cast (K.graph.adj_comm b a)
  let l' := l.cast (L.graph.adj_comm d c)
  let r : ℂ := (√(K.weight a * L.weight d / (K.weight b * L.weight c)) : ℝ)
  have hα (n' : α.Edge a c) : α.value k n n' l = r * conj (α.value k' n' n l') :=
    α.isBiunitary.renormalization k' n' n l'
  have hβ (m' : β.Edge b d) : β.value k m' m l = r * conj (β.value k' m m' l') :=
    β.isBiunitary.renormalization k' m m' l'
  calc ∑ m', (T b d)ᴴ n m' * β.value k m' m l
      = r * conj (∑ m', β.value k' m m' l' * T b d m' n) := by
        simp only [map_sum, map_mul, hβ, Finset.mul_sum, Matrix.conjTranspose_apply,
          RCLike.star_def]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ n', α.value k n n' l * (T a c)ᴴ n' m := by
        rw [← hT k' m n l']
        simp only [map_sum, map_mul, hα, Finset.mul_sum, Matrix.conjTranspose_apply,
          RCLike.star_def]
        exact Finset.sum_congr rfl fun _ _ => by ring

/-- Value. A flat field of the identity connection has the same value at both ends of every edge. So
a connected graph has the multiples of the identity only. -/
theorem mem_flatFields_one_iff (T : ∀ v w, Matrix ((one K).Edge v w) ((one K).Edge v w) ℂ) :
    T ∈ (one K).flatFields (one K) ↔
      ∀ a b, K.graph.adj a b ≠ 0 → T a a ⟨rfl⟩ ⟨rfl⟩ = T b b ⟨rfl⟩ ⟨rfl⟩ := by
  have hsum (v : V) (f : (one K).Edge v v → ℂ) : ∑ m, f m = f ⟨rfl⟩ :=
    haveI : Subsingleton ((one K).Edge v v) := inferInstanceAs (Subsingleton (PLift (v = v)))
    Fintype.sum_subsingleton f ⟨rfl⟩
  constructor
  · intro hT a b h
    let k : Fin (K.graph.adj a b) := ⟨0, Nat.pos_of_ne_zero h⟩
    have hk : (one K).value k ⟨rfl⟩ ⟨rfl⟩ k = 1 := by simp [one]
    simpa [hsum, hk] using hT k ⟨rfl⟩ ⟨rfl⟩ k
  · rintro h a b _ _ k ⟨rfl⟩ ⟨rfl⟩ l
    rw [hsum, hsum, h a b k.pos.ne', mul_comm]

/-- Value. The connection of the Dynkin diagram `A₃` has the multiples of the identity only, so it
is irreducible. -/
theorem mem_flatFields_three_iff
    (T : ∀ v w, Matrix (Sanity.three.Edge v w) (Sanity.three.Edge v w) ℂ) :
    T ∈ Sanity.three.flatFields Sanity.three ↔ ∃ x : ℂ, T = fun _ _ => x • 1 := by
  constructor
  · intro hT
    have hE (a c : Fin 3) : Subsingleton (Sanity.three.Edge a c) := by
      change Subsingleton (Fin (if (a = 1) ≠ (c = 1) then 1 else 0))
      split_ifs <;> infer_instance
    have key {a b c d : Fin 3} (k : Fin (if (a = 1) ≠ (b = 1) then 1 else 0))
        (m : Sanity.three.Edge a c) (n : Sanity.three.Edge b d)
        (l : Fin (if (c = 1) ≠ (d = 1) then 1 else 0)) : T a c m m = T b d n n := by
      have h := hT k m n l
      rw [Fintype.sum_subsingleton _ m, Fintype.sum_subsingleton _ n, mul_comm] at h
      refine mul_left_cancel₀ ?_ h
      change FourGraphs.Sanity.cornerThree a b c d ≠ 0
      unfold FourGraphs.Sanity.cornerThree
      split_ifs <;> simp
    have e {a c : Fin 3} (h : (a = 1) ≠ (c = 1)) : Fin (if (a = 1) ≠ (c = 1) then 1 else 0) :=
      ⟨0, by simp [h]⟩
    refine ⟨T 1 0 (e (by decide)) (e (by decide)), ?_⟩
    ext v w m m'
    obtain rfl := Subsingleton.elim m m'
    have hm : (v = 1) ≠ (w = 1) := by
      by_contra h
      exact absurd (Fin.pos m) (by simp [h])
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    by_cases hv : v = 1
    · subst hv
      have hw : (w = 1) ≠ ((1 : Fin 3) = 1) := hm.symm
      exact (key (b := 0) (d := 1) (e (by decide)) m (e (by decide)) (e hw)).trans
        (key (e (by decide)) (e (by decide)) (e (by decide)) (e (by decide))).symm
    · obtain rfl : w = 1 := by simpa [hv] using hm
      exact key (b := 1) (d := 0) (e hm) m (e (by decide)) (e (by decide))
  · rintro ⟨x, rfl⟩
    exact Submodule.smul_mem _ x (one_mem_flatFields _)

/-- The connection that arises from `α` by a gauge. -/
noncomputable def gauged (α : BiunitaryConnection K L)
    (u : (fourGraphs K L α.Edge α.side_eq).Gauge) : BiunitaryConnection K L :=
  { α with value := u.act α.value, isBiunitary := u.isBiunitary_act α.isBiunitary }

/-- Link. The matrices of a vertical gauge form a flat field from the new connection to the old one.
-/
theorem vertical_mem_flatFields (α : BiunitaryConnection K L)
    (u : (fourGraphs K L α.Edge α.side_eq).Gauge) (h : u.upper = 1) (h' : u.lower = 1) :
    (fun v w => (u.vertical v w).1) ∈ (gauged α u).flatFields α := by
  intro a b c d k m n l
  have hu (m m' : α.Edge a c) : ∑ j, (u.vertical a c).1 m j * conj ((u.vertical a c).1 m' j) =
      if m = m' then 1 else 0 := by
    have := congrFun₂ (Matrix.mem_unitaryGroup_iff.1 (u.vertical a c).2) m m'
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  have hact (m' : α.Edge a c) : (gauged α u).value k m' n l =
      ∑ i, ∑ j, conj ((u.vertical a c).1 i m') * α.value k i j l * (u.vertical b d).1 j n := by
    change u.act α.value k m' n l = _
    simp [FourGraphs.Gauge.act, h, h', Matrix.one_apply]
  calc ∑ m', (u.vertical a c).1 m m' * (gauged α u).value k m' n l
      = ∑ i, ∑ m', (u.vertical a c).1 m m' * conj ((u.vertical a c).1 i m') *
          ∑ j, α.value k i j l * (u.vertical b d).1 j n := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m' _ => by simp only [hact, Finset.mul_sum, mul_assoc]
    _ = ∑ n', α.value k m n' l * (u.vertical b d).1 n' n := by
        simp only [← Finset.sum_mul, hu]
        simp

end Published2.Paragroup.BiunitaryConnection.FlatFieldSanity
