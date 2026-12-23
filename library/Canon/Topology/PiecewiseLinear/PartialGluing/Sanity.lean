/-
Tests for partial gluings of tetrahedra and their words.
-/
import Canon.Topology.PiecewiseLinear.PartialGluing
import Canon.Complexity.Encoding.Sanity
import Canon.Models.DoubledTetrahedron
import Canon.Lemmas.Topology.SimplexBallHomeomorph
import Canon.Lemmas.TopManifold.Closed
import Mathlib.Data.ZMod.Basic

/-!
# Tests: partial gluings

* A gluing of all faces and its partial gluing make the same identifications, so the doubled
  tetrahedron realises the 3-sphere.
* One free tetrahedron realises a closed ball, which is not the 3-sphere; free tetrahedra are
  disjoint.
* Two faces of one tetrahedron may be glued, by a map that the data record.
* Matched faces come in pairs.
* The word determines the data; its values in the examples; its length is
  at least `n` and at most a multiple of `n log n`.
-/

namespace PartialGluing.Sanity

open Metric Computability

variable {n : ℕ}

/-- A gluing of all faces and its partial gluing make the same identifications. -/
theorem glued_toPartialGluing (g : TetrahedralGluing (Fin n))
    (x y : Σ _ : Fin n, stdSimplex ℝ (Fin 4)) : g.toPartialGluing.Glued x y ↔ g.Glued x y := by
  simp only [PartialGluing.Glued, TetrahedralGluing.Glued, TetrahedralGluing.toPartialGluing,
    Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, f, σ, ⟨rfl, rfl⟩, h₀, h₁, h₂⟩
    exact ⟨a, h₀, h₁, h₂⟩
  · rintro ⟨a, h₀, h₁, h₂⟩
    exact ⟨a, _, _, ⟨rfl, rfl⟩, h₀, h₁, h₂⟩

/-- A gluing of all faces and its partial gluing have homeomorphic spaces. -/
theorem nonempty_toPartialGluing_homeomorph (g : TetrahedralGluing (Fin n)) :
    Nonempty (g.toPartialGluing.space ≃ₜ g.space) := by
  have h : g.toPartialGluing.Glued = g.Glued :=
    funext₂ fun x y => propext (glued_toPartialGluing g x y)
  suffices key : ∀ R, R = g.Glued → Nonempty (Quot R ≃ₜ g.space) from key _ h
  rintro R rfl
  exact ⟨Homeomorph.refl _⟩

/-- The doubled tetrahedron realises the 3-sphere. -/
theorem doubled_sphere :
    Nonempty (Canon.Models.DoubledTetrahedron.doubleGluing.toPartialGluing.space ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨e⟩ := nonempty_toPartialGluing_homeomorph Canon.Models.DoubledTetrahedron.doubleGluing
  exact ⟨e.trans Canon.Models.DoubledTetrahedron.kHomeoSphere⟩

/-- Tetrahedra with all faces free. -/
def free (n : ℕ) : PartialGluing n where
  pairing _ := none
  pairing_symm _ _ _ h := by simp at h
  pairing_ne _ _ _ h := by simp at h
  pairing_opposite _ _ _ h := by simp at h

/-- Free tetrahedra are disjoint: the realised space has the same points as their disjoint
union, with the same topology. -/
theorem nonempty_free_homeomorph (n : ℕ) :
    Nonempty ((free n).space ≃ₜ Σ _ : Fin n, stdSimplex ℝ (Fin 4)) := by
  have h : ∀ x y, ¬ (free n).Glued x y := fun x y ⟨a, g, σ, hp, _⟩ => by simp [free] at hp
  let f : (free n).space → Σ _ : Fin n, stdSimplex ℝ (Fin 4) :=
    Quot.lift id fun x y hxy => (h x y hxy).elim
  exact ⟨{ toFun := f
           invFun := Quot.mk _
           left_inv := Quot.ind fun _ => rfl
           right_inv := fun _ => rfl
           continuous_toFun := isQuotientMap_quot_mk.continuous_iff.2 continuous_id
           continuous_invFun := continuous_quot_mk }⟩

/-- One free tetrahedron realises a closed ball and not the 3-sphere. -/
theorem free_one :
    Nonempty ((free 1).space ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      IsEmpty ((free 1).space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨e⟩ := nonempty_free_homeomorph 1
  obtain ⟨b⟩ := SimplexBall.nonempty_homeomorph_closedBall 3
  let u : (Σ _ : Fin 1, stdSimplex ℝ (Fin 4)) ≃ₜ stdSimplex ℝ (Fin 4) :=
    { toFun := fun x => x.2
      invFun := fun x => ⟨0, x⟩
      left_inv := fun ⟨i, x⟩ => by rw [Subsingleton.elim i 0]
      right_inv := fun _ => rfl
      continuous_toFun := continuous_sigma fun _ => continuous_id
      continuous_invFun := continuous_sigmaMk (σ := fun _ : Fin 1 => stdSimplex ℝ (Fin 4)) }
  let v := (e.trans u).trans b
  exact ⟨⟨v⟩, ⟨fun f => TopManifold.not_isClosedManifold_closedBall
    (((TopManifold.isClosedManifold_sphere 3).of_homeomorph f.symm).of_homeomorph v)⟩⟩

/-- One tetrahedron with its faces `0` and `1` glued by exchanging these labels, the others
free. -/
def folded : PartialGluing 1 where
  pairing f := if f.2 = 0 then some ((0, 1), Equiv.swap 0 1)
    else if f.2 = 1 then some ((0, 0), Equiv.swap 0 1) else none
  pairing_symm := by decide
  pairing_ne := by decide
  pairing_opposite := by decide

/-- The folded tetrahedron identifies the corner `1` with the corner `0`. -/
theorem folded_glued :
    folded.Glued ⟨0, Pi.single 1 1, single_mem_stdSimplex ℝ 1⟩
      ⟨0, Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩ := by
  refine ⟨0, (0, 1), Equiv.swap 0 1, rfl, rfl, rfl, fun c => ?_⟩
  fin_cases c <;> simp [Equiv.swap_apply_def]

/-- A point off the faces is identified with nothing. -/
theorem not_glued_of_pos (G : PartialGluing n) (x y : Σ _ : Fin n, stdSimplex ℝ (Fin 4))
    (hx : ∀ a, 0 < (x.2 : Fin 4 → ℝ) a) : ¬ G.Glued x y := fun ⟨a, _, _, _, h, _⟩ =>
  (hx a).ne' h

/-- No two interior points are identified, so a gluing of at least one tetrahedron realises
infinitely many points. -/
theorem infinite_space : ∀ {n : ℕ} (G : PartialGluing (n + 1)), Infinite G.space := by
  intro n G
  classical
  let φ : G.space → ℝ := Quot.lift
    (fun x => if ∀ a, 0 < (x.2 : Fin 4 → ℝ) a then (x.2 : Fin 4 → ℝ) 0 else 0)
    fun x y ⟨a, g, σ, _, ha, _, hc⟩ => by
      have hy : (y.2 : Fin 4 → ℝ) (σ a) = 0 := (hc a).trans ha
      rw [if_neg fun h => (h a).ne' ha, if_neg fun h => (h (σ a)).ne' hy]
  have := (Set.Ioo_infinite (zero_lt_one (α := ℝ))).to_subtype
  refine Infinite.of_injective (β := Set.Ioo (0 : ℝ) 1)
    (fun t => Quot.mk _ ⟨0, ⟨fun i => if i = 0 then (t : ℝ) else (1 - t) / 3, ?_, ?_⟩⟩) ?_
  · intro i; dsimp; split <;> linarith [t.2.1, t.2.2]
  · simp [Fin.sum_univ_four]; ring
  · intro t t' h
    have hp : ∀ (s : Set.Ioo (0 : ℝ) 1) (i : Fin 4),
        0 < if i = 0 then (s : ℝ) else (1 - s) / 3 := fun s i => by
      split <;> linarith [s.2.1, s.2.2]
    exact Subtype.ext <| ((if_pos (hp t)).symm.trans (congrArg φ h)).trans (if_pos (hp t'))

/-- The space has the quotient topology: a map out of it is continuous exactly when it is
continuous on every tetrahedron. -/
theorem continuous_space_iff (G : PartialGluing n) {X : Type*} [TopologicalSpace X]
    (f : G.space → X) :
    Continuous f ↔ ∀ t : Fin n, Continuous fun x : stdSimplex ℝ (Fin 4) =>
      f (Quot.mk G.Glued ⟨t, x⟩) :=
  isQuotientMap_quot_mk.continuous_iff.trans continuous_sigma_iff

/-- No face is matched with itself. -/
theorem pairing_ne_self (G : PartialGluing n) (f : Fin n × Fin 4) (σ : Equiv.Perm (Fin 4)) :
    G.pairing f ≠ some (f, σ) := fun h => G.pairing_ne f f σ h rfl

/-- Matched faces come in pairs: their number is even. -/
theorem even_card_matched (G : PartialGluing n) :
    Even (Finset.univ.filter fun f : Fin n × Fin 4 => (G.pairing f).isSome).card := by
  have hp : ∀ f, (G.pairing f).isSome → ∃ g σ, G.pairing f = some (g, σ) := fun f h => by
    obtain ⟨⟨g, σ⟩, hg⟩ := Option.isSome_iff_exists.1 h
    exact ⟨g, σ, hg⟩
  let p : Fin n × Fin 4 → Fin n × Fin 4 := fun f => ((G.pairing f).map Prod.fst).getD f
  have key : ∑ _f ∈ Finset.univ.filter fun f : Fin n × Fin 4 => (G.pairing f).isSome,
      (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun f _ => p f) (fun _ _ => by decide) ?_ ?_ ?_ <;>
      intro f hf <;> obtain ⟨g, σ, hg⟩ := hp f (Finset.mem_filter.1 hf).2 <;>
      have hg' := G.pairing_symm f g σ hg
    · intro _
      simpa [p, hg] using G.pairing_ne f g σ hg
    · simp [p, hg, hg']
    · simp [p, hg, hg']
  exact (ZMod.natCast_eq_zero_iff_even).1 (by simpa using key)

/-- The bijection of a matched face carries the three corners of the face to those of its
partner, and the partner is matched back by the inverse bijection. -/
theorem pairing_corners (G : PartialGluing n) {f g : Fin n × Fin 4} {σ : Equiv.Perm (Fin 4)}
    (h : G.pairing f = some (g, σ)) :
    (∀ c, c ≠ f.2 → σ c ≠ g.2) ∧ G.pairing g = some (f, σ⁻¹) :=
  ⟨fun _ hc e => hc (σ.injective (e.trans (G.pairing_opposite f g σ h).symm)),
    G.pairing_symm f g σ h⟩

/-- The numbers of one face can be read off from the front of a list. -/
theorem faceEntry_append_inj {o o' : Option ((Fin n × Fin 4) × Equiv.Perm (Fin 4))}
    {r r' : List ℕ} (h : faceEntry o ++ r = faceEntry o' ++ r') : o = o' ∧ r = r' := by
  rcases o with _ | ⟨⟨t, a⟩, σ⟩ <;> rcases o' with _ | ⟨⟨t', a'⟩, σ'⟩
  · simpa [faceEntry] using h
  · simp [faceEntry] at h
  · simp [faceEntry] at h
  · simp only [faceEntry, List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append,
      List.cons.injEq, true_and, Fin.val_inj] at h
    obtain ⟨ht, ha, h₀, h₁, h₂, h₃, hr⟩ := h
    refine ⟨?_, hr⟩
    have : σ = σ' := by
      ext c
      fin_cases c <;> simp_all [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [ht, ha, this]

/-- Concatenated entries determine each entry. -/
theorem flatMap_faceEntry_inj {ι : Type} {u v : ι → Option ((Fin n × Fin 4) × Equiv.Perm (Fin 4))}
    (l : List ι) {r r' : List ℕ}
    (h : l.flatMap (fun i => faceEntry (u i)) ++ r = l.flatMap (fun i => faceEntry (v i)) ++ r') :
    (∀ i ∈ l, u i = v i) ∧ r = r' := by
  induction l generalizing r r' with
  | nil => exact ⟨by simp, by simpa using h⟩
  | cons i l ih =>
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨h₁, h₂⟩ := faceEntry_append_inj h
    obtain ⟨h₃, h₄⟩ := ih h₂
    exact ⟨by simpa [h₁] using h₃, h₄⟩

/-- The order of the faces in the word: tetrahedron by tetrahedron. -/
theorem flatMap_faces (u : Fin n × Fin 4 → Option ((Fin n × Fin 4) × Equiv.Perm (Fin 4))) :
    ((List.finRange n).flatMap fun t => (List.finRange 4).flatMap fun a => faceEntry (u (t, a))) =
      (List.finRange n ×ˢ List.finRange 4).flatMap fun f => faceEntry (u f) := by
  simp [List.product, List.flatMap_assoc, List.flatMap_map, SProd.sprod]

/-- The word determines the number of tetrahedra and the data. -/
theorem code_injective {m : ℕ} {G : PartialGluing n} {H : PartialGluing m}
    (h : G.code = H.code) : ∃ e : n = m, e ▸ G = H := by
  have h' := Complexity.natListCode_injective h
  simp only [List.cons.injEq] at h'
  obtain ⟨rfl, h'⟩ := h'
  refine ⟨rfl, ?_⟩
  rw [flatMap_faces G.pairing, flatMap_faces H.pairing] at h'
  have hall := (flatMap_faceEntry_inj (u := G.pairing) (v := H.pairing)
    (List.finRange n ×ˢ List.finRange 4) (r := []) (r' := []) (by rw [h'])).1
  obtain ⟨p, _, _, _⟩ := G
  obtain ⟨q, _, _, _⟩ := H
  have : p = q := funext fun f => hall f (List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩)
  subst this
  rfl

/-- The word of one free tetrahedron: the number 1 and four zeros. -/
theorem code_free_one : (free 1).code = Complexity.natListCode [1, 0, 0, 0, 0] := rfl

/-- The word of the folded tetrahedron. -/
theorem code_folded : folded.code =
    Complexity.natListCode [1, 1, 0, 1, 1, 0, 2, 3, 1, 0, 0, 1, 0, 2, 3, 0, 0] := by
  decide +kernel

/-- The word of the doubled tetrahedron starts with the two tetrahedra; the face 0 of the first is
glued to the face 0 of the second by the identity of the labels. -/
theorem code_doubled :
    ∃ rest, Canon.Models.DoubledTetrahedron.doubleGluing.toPartialGluing.code =
      Complexity.natListCode ([2, 1, 1, 0, 0, 1, 2, 3] ++ rest) :=
  ⟨_, rfl⟩

/-- The word of one free tetrahedron, symbol by symbol: the numeral `1` and four numerals `0`. -/
theorem code_free_one_symbols : (free 1).code =
    [.bit true, .comma, .bit false, .comma, .bit false, .comma, .bit false, .comma,
      .bit false, .comma] := by
  decide +kernel

/-- The number of tetrahedra is at most the length of the word. -/
theorem le_length_code (G : PartialGluing n) : n ≤ G.code.length := by
  rw [code, Complexity.length_natListCode]
  have key : ∀ l : List ℕ, l.length ≤ (l.map fun a => Nat.log 2 a + 2).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  refine le_trans ?_ (key _)
  simp only [List.length_cons, List.length_flatMap]
  have : ∀ o : Option ((Fin n × Fin 4) × Equiv.Perm (Fin 4)), 1 ≤ (faceEntry o).length := by
    rintro (_ | ⟨g, σ⟩) <;> simp [faceEntry]
  have h := List.card_nsmul_le_sum ((List.finRange n).map fun t =>
      ((List.finRange 4).map fun a => (faceEntry (G.pairing (t, a))).length).sum) 1 (by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨t, _, rfl⟩ := hx
    have := this (G.pairing (t, 0))
    simp only [List.finRange_succ, List.map_cons, List.sum_cons]
    omega)
  simp only [List.length_map, List.length_finRange, smul_eq_mul, mul_one] at h
  omega

/-- The length of the word is `O(n log n)` in the number `n` of tetrahedra: at most `28 n + 1`
numerals, each with at most `log₂ (n + 4) + 1` digits and a comma. -/
theorem length_code_le (G : PartialGluing n) :
    G.code.length ≤ (28 * n + 1) * (Nat.log 2 (n + 4) + 2) := by
  rw [code, Complexity.length_natListCode]
  have hb : ∀ a ∈ n :: (List.finRange n).flatMap (fun t =>
      (List.finRange 4).flatMap fun a => faceEntry (G.pairing (t, a))),
      Nat.log 2 a + 2 ≤ Nat.log 2 (n + 4) + 2 := by
    intro a ha
    have : a ≤ n + 4 := by
      simp only [List.mem_cons, List.mem_flatMap] at ha
      rcases ha with rfl | ⟨t, _, b, _, hab⟩
      · omega
      · revert hab
        rcases G.pairing (t, b) with _ | ⟨⟨s, c⟩, σ⟩
        · simp [faceEntry]
          omega
        · simp only [faceEntry, List.mem_cons, List.mem_ofFn]
          rintro (rfl | rfl | rfl | ⟨i, rfl⟩) <;> omega
    have := Nat.log_mono_right (b := 2) this
    omega
  refine le_trans (List.sum_le_card_nsmul _ (Nat.log 2 (n + 4) + 2) ?_) ?_
  · intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact hb a ha
  · rw [List.length_map, smul_eq_mul]
    refine Nat.mul_le_mul_right _ ?_
    simp only [List.length_cons, List.length_flatMap]
    have h4 : ∀ t : Fin n,
        ((List.finRange 4).map fun a => (faceEntry (G.pairing (t, a))).length).sum ≤ 28 := by
      intro t
      have : ∀ o : Option ((Fin n × Fin 4) × Equiv.Perm (Fin 4)), (faceEntry o).length ≤ 7 := by
        rintro (_ | ⟨g, σ⟩) <;> simp [faceEntry]
      have h₀ := this (G.pairing (t, 0))
      have h₁ := this (G.pairing (t, 1))
      have h₂ := this (G.pairing (t, 2))
      have h₃ := this (G.pairing (t, 3))
      simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      simp only [show (Fin.succ (2 : Fin 3)) = (3 : Fin 4) from rfl]
      omega
    have h := List.sum_le_card_nsmul ((List.finRange n).map fun t =>
        ((List.finRange 4).map fun a => (faceEntry (G.pairing (t, a))).length).sum) 28 (by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨t, _, rfl⟩ := hx
      exact h4 t)
    simp only [List.length_map, List.length_finRange, smul_eq_mul] at h
    omega

end PartialGluing.Sanity
