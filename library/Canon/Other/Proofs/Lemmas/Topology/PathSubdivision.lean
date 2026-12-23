import Canon.Other.Proofs.Lemmas.Skein.BandModel.Bars
import Mathlib.Topology.Subpath

/-!
# Paths through the same chain of simply connected sets

Two paths with common ends that can be cut up so that their pieces run through the same simply
connected sets, in the same order, are homotopic, provided the cut points between neighbouring
sets are joined inside both.
-/

open Set unitInterval

namespace Canon

variable {X : Type*} [TopologicalSpace X] {a b : X}

/-- Subpaths that run through the same simply connected sets are homotopic after joining their
ends inside those sets. -/
theorem homotopic_subpath_of_subdivision {c d : X} (p : Path a b) (q : Path c d) (t u : ℕ → I)
    (A : ℕ → Set X) (γ : ∀ i, Path (p (t i)) (q (u i))) :
    ∀ n, (∀ i < n, IsSimplyConnected (A i)) → (∀ i < n, p '' uIcc (t i) (t (i + 1)) ⊆ A i) →
      (∀ i < n, q '' uIcc (u i) (u (i + 1)) ⊆ A i) →
      (∀ i < n, range (γ i) ⊆ A i ∧ range (γ (i + 1)) ⊆ A i) →
      ((p.subpath (t 0) (t n)).trans (γ n)).Homotopic ((γ 0).trans (q.subpath (u 0) (u n))) := by
  intro n
  induction n with
  | zero =>
    intros
    rw [Path.subpath_self, Path.subpath_self]
    exact ⟨(Path.Homotopy.reflTrans _).trans (Path.Homotopy.transRefl _).symm⟩
  | succ n ih =>
    intro hA hp hq hγ
    obtain ⟨h₀, h₁⟩ := hγ n n.lt_succ_self
    have hr : ((p.subpath (t n) (t (n + 1))).trans (γ (n + 1))).Homotopic
        ((γ n).trans (q.subpath (u n) (u (n + 1)))) := by
      refine Skein.BandModel.homotopic_of_range_subset (hA n n.lt_succ_self) ?_ ?_
      · rw [Path.trans_range, union_subset_iff, Path.range_subpath]
        exact ⟨hp n n.lt_succ_self, h₁⟩
      · rw [Path.trans_range, union_subset_iff, Path.range_subpath]
        exact ⟨h₀, hq n n.lt_succ_self⟩
    have hih := ih (fun i hi => hA i (hi.trans n.lt_succ_self))
      (fun i hi => hp i (hi.trans n.lt_succ_self)) (fun i hi => hq i (hi.trans n.lt_succ_self))
      fun i hi => hγ i (hi.trans n.lt_succ_self)
    have split : ∀ {x y : X} (r : Path x y) (w : ℕ → I),
        ((r.subpath (w 0) (w n)).trans (r.subpath (w n) (w (n + 1)))).Homotopic
          (r.subpath (w 0) (w (n + 1))) := fun r w => ⟨Path.Homotopy.subpathTransSubpath r _ _ _⟩
    have assoc : ∀ {x y z w : X} (r : Path x y) (r' : Path y z) (r'' : Path z w),
        ((r.trans r').trans r'').Homotopic (r.trans (r'.trans r'')) := fun r r' r'' =>
      ⟨Path.Homotopy.transAssoc r r' r''⟩
    exact ((((split p t).symm.hcomp (.refl _)).trans (assoc _ _ _)).trans
      ((Path.Homotopic.refl _).hcomp hr)).trans (((assoc _ _ _).symm.trans
      (hih.hcomp (.refl _))).trans ((assoc _ _ _).trans
      ((Path.Homotopic.refl _).hcomp (split q u))))

/-- Paths with common ends cut up into pieces that run in the same simply connected sets are
homotopic if their cut points are joined inside the neighbouring sets. -/
theorem homotopic_of_subdivision (p q : Path a b) {n : ℕ} (t u : ℕ → I) (ht₀ : t 0 = 0)
    (hu₀ : u 0 = 0) (htn : t (n + 1) = 1) (hun : u (n + 1) = 1) (A : ℕ → Set X)
    (hA : ∀ i ≤ n, IsSimplyConnected (A i))
    (hp : ∀ i ≤ n, p '' uIcc (t i) (t (i + 1)) ⊆ A i)
    (hq : ∀ i ≤ n, q '' uIcc (u i) (u (i + 1)) ⊆ A i)
    (hjoin : ∀ i < n, JoinedIn (A i ∩ A (i + 1)) (p (t (i + 1))) (q (u (i + 1)))) :
    p.Homotopic q := by
  classical
  have h0 : p (t 0) = q (u 0) := by rw [ht₀, hu₀, p.source, q.source]
  have he : p (t (n + 1)) = q (u (n + 1)) := by rw [htn, hun, p.target, q.target]
  have hj' : ∀ i, 0 < i → i ≤ n → JoinedIn (A (i - 1) ∩ A i) (p (t i)) (q (u i)) := by
    intro i hi hin
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 hi
    exact hjoin k (by omega)
  let γ : ∀ i, Path (p (t i)) (q (u i)) := fun i =>
    if h : p (t i) = q (u i) then (Path.refl (p (t i))).cast rfl h.symm
    else if h' : 0 < i ∧ i ≤ n then
      (hj' i h'.1 h'.2).somePath
    else (p.subpath (t i) 1).trans ((q.subpath 1 (u i)).cast (by rw [p.target, q.target]) rfl)
  have hmain := homotopic_subpath_of_subdivision p q t u A γ (n + 1)
    (fun i hi => hA i (by omega)) (fun i hi => hp i (by omega)) (fun i hi => hq i (by omega)) ?_
  · have hdrop : ∀ {x y : X} (r : Path x y) {y' : X} (h : y' = y) (h' : y = y'),
        (r.trans ((Path.refl y).cast rfl h)).Homotopic (r.cast rfl h) := fun {x y} r y' h _ => by
      subst h
      exact ⟨Path.Homotopy.transRefl r⟩
    have hdrop' : ∀ {x y x' : X} (r : Path x y) (h : x = x'),
        (((Path.refl x').cast rfl h).trans r).Homotopic (r.cast h.symm rfl) :=
          fun {x y x'} r h => by
      subst h
      exact ⟨Path.Homotopy.reflTrans r⟩
    have hγ0 : γ 0 = (Path.refl _).cast rfl h0.symm := dif_pos h0
    have hγn : γ (n + 1) = (Path.refl _).cast rfl he.symm := dif_pos he
    rw [hγ0, hγn] at hmain
    have h := (((hdrop _ he.symm he).symm.trans hmain).trans (hdrop' _ h0.symm)).pathCast
      (show a = p (t 0) by rw [ht₀, p.source]) (show b = q (u (n + 1)) by rw [hun, q.target])
    convert h using 1 <;> ext s <;> simp [Path.subpath, ht₀, hu₀, htn, hun]
  · intro i hi
    have mem : ∀ j, j ≤ n + 1 → (j = i ∨ j = i + 1) → range (γ j) ⊆ A i := by
      intro j hj hji
      simp only [γ]
      split_ifs with h h'
      · rintro _ ⟨s, rfl⟩
        refine hp i (by omega) ⟨t j, ?_, rfl⟩
        rcases hji with rfl | rfl
        exacts [left_mem_uIcc, right_mem_uIcc]
      · rintro _ ⟨s, rfl⟩
        have hk := (hj' j h'.1 h'.2).somePath_mem s
        rcases hji with rfl | rfl
        · exact hk.2
        · simpa using hk.1
      · exfalso
        rcases Nat.eq_zero_or_pos j with rfl | hpos
        · exact h h0
        · obtain rfl : j = n + 1 := by omega
          exact h he
    exact ⟨mem i (by omega) (.inl rfl), mem (i + 1) (by omega) (.inr rfl)⟩

end Canon
