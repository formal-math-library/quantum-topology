/-
A type that no face represents forces a Scharlemann cycle: proof.
-/
import Canon.Lemmas.LabelledGraph.Dichotomy
import Canon.Lemmas.LabelledGraph.OfKnot
import Canon.Port.ScharlemannCycle.Statements

/-!
# A type represented by no face forces a Scharlemann cycle: proof

The graphs, their pairing and the sphere faces are read with Boolean signs and handed to
`LabelledGraph.Paired.exists_scharlemann_cycle_of_not_uniform`.
-/

open Function

namespace Knot.LabelledGraph

universe u v w x

variable {V : Type u} {W : Type v} {F : Type w} {m n : ℕ}

/-- A pairing read with Boolean signs. -/
private def Pairing.toPaired {Γ : LabelledGraph V m} {Γ' : LabelledGraph W n} (P : Pairing Γ Γ') :
    _root_.LabelledGraph.Paired (_root_.LabelledGraph.ofKnot Γ)
      (_root_.LabelledGraph.ofKnot Γ') where
  dart := P.endpoint
  dart_edge := P.endpoint_partner
  label := P.label
  dart_fst := P.fst_endpoint
  sign_label i := by simp [_root_.LabelledGraph.ofKnot, P.vertexSign_label]
  shift := P.shift
  periodic_label := P.periodic_label
  eq_add_of_label_eq := P.exists_nsmul_of_label_eq

/-- A face of characteristic one has one boundary walk. -/
private theorem sameCycle_of_faceEuler_eq_one {Γ : LabelledGraph V m} {face : V × ZMod m → F}
    {f : F} (hf : Γ.faceEuler face f = 1) {c c' : V × ZMod m} (hc : face c = f)
    (hc' : face c' = f) : Γ.boundaryStep.SameCycle c c' := by
  obtain ⟨S, hS⟩ := Set.ncard_eq_one.1
    (show (Γ.boundaryWalks face f).ncard = 1 by rw [faceEuler] at hf; omega)
  have h1 : {x | Γ.boundaryStep.SameCycle c x} ∈ Γ.boundaryWalks face f := ⟨c, hc, rfl⟩
  have h2 : {x | Γ.boundaryStep.SameCycle c' x} ∈ Γ.boundaryWalks face f := ⟨c', hc', rfl⟩
  rw [hS, Set.mem_singleton_iff] at h1 h2
  exact (Set.ext_iff.1 (h1.trans h2.symm) c').2 (Equiv.Perm.SameCycle.refl _ _)

/-- A face of the sphere has a boundary walk. -/
private theorem IsSphereFaceMap.faceEuler_le_one [Fintype F] {Γ : LabelledGraph V m}
    {face : V × ZMod m → F} (h : Γ.IsSphereFaceMap face) (f : F) : Γ.faceEuler face f ≤ 1 := by
  have := h.finite
  obtain ⟨c, hc⟩ := h.surjective f
  have : (Γ.boundaryWalks face f).Nonempty := ⟨_, c, hc, rfl⟩
  have := this.ncard_pos (Set.toFinite _)
  rw [faceEuler]
  omega

/-- The faces of a graph on the sphere as regions left by all its edges. -/
private noncomputable def IsSphereFaceMap.toRegions [Fintype V] [Fintype F] [NeZero m]
    {Γ : LabelledGraph V m} {face : V × ZMod m → F} (h : Γ.IsSphereFaceMap face) :
    (_root_.LabelledGraph.ofKnot Γ).Regions Finset.univ F where
  region := face
  euler := Γ.faceEuler face
  mem_edge := by simp
  region_side := _root_.LabelledGraph.ofKnot_face_side h.isFaceMap
  region_removed := by simp
  euler_le_one := h.faceEuler_le_one
  euler_formula := by simpa [Nat.card_eq_fintype_card] using h.euler_formula
  eq_of_euler_eq_one x hx g _ hg c c' hc hc' := by
    have hstep : ∀ a, face a = x →
        face (Γ.boundaryStep a) = x ∧ g (Γ.boundaryStep a) = g a := fun a ha => by
      have ha' : Γ.ccwCorner (Γ.cornerEndpoint a) = a := Γ.cornerEndpoint.symm_apply_apply a
      have hb : Γ.boundaryStep a = Γ.cwCorner (Γ.partner (Γ.cornerEndpoint a)) := rfl
      have hside := h.isFaceMap (Γ.cornerEndpoint a)
      have hsw := hg (Γ.cornerEndpoint a) (Finset.mem_univ _) (by simpa [ha'] using ha)
      simp only [_root_.LabelledGraph.SideSwitches, not_not, _root_.LabelledGraph.ofKnot_after,
        _root_.LabelledGraph.ofKnot_before, _root_.LabelledGraph.ofKnot_edge, ha', ← hb] at hsw
      rw [ha', ← hb, ha] at hside
      exact ⟨hside.symm, hsw.symm⟩
    have hiter : ∀ k : ℕ, face ((Γ.boundaryStep ^ k) c) = x ∧
        g ((Γ.boundaryStep ^ k) c) = g c := fun k => by
      induction k with
      | zero => exact ⟨hc, rfl⟩
      | succ k ih =>
        obtain ⟨h₁, h₂⟩ := hstep _ ih.1
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ⟨h₁, h₂.trans ih.2⟩
    obtain ⟨k, hk⟩ := (sameCycle_of_faceEuler_eq_one hx hc hc').exists_nat_pow_eq
    rw [← hk, (hiter k).2]

/-- Around a face whose corners all lie between the same two different labels the vertices have
one sign. -/
private theorem vertexSign_eq_of_cycle {Γ : LabelledGraph W n} {face : W × ZMod n → F}
    (hface : Γ.IsFaceMap face) {p : ℕ} [NeZero p] {v : ZMod p → W} {i : ZMod n} (hi : i + 1 ≠ i)
    (hedge : ∀ k, Γ.partner (v k, i + 1) = (v (k + 1), i))
    (hbound : ∀ c, face c = face (v 0, i) ↔ ∃ k, c = (v k, i)) (k l : ZMod p) :
    Γ.vertexSign (v k) = Γ.vertexSign (v l) := by
  have hback : ∀ k, Γ.vertexSign (v k) = 1 → Γ.vertexSign (v (k - 1)) = 1 := fun k hk => by
    rcases Int.units_eq_one_or (Γ.vertexSign (v (k - 1))) with h | h
    · exact h
    have he : Γ.partner (v k, i) = (v (k - 1), i + 1) := by
      have := congrArg Γ.partner (hedge (k - 1))
      rw [Γ.partner_partner, sub_add_cancel] at this
      exact this.symm
    have hf := hface (v k, i)
    simp [ccwCorner, cwCorner, he, hk, h, (hbound (v k, i)).2 ⟨k, rfl⟩] at hf
    obtain ⟨j, hj⟩ := (hbound _).1 hf.symm
    exact absurd (congrArg Prod.snd hj) hi
  have hall : ∀ k l, Γ.vertexSign (v k) = 1 → Γ.vertexSign (v l) = 1 := fun k l hk => by
    have hsteps : ∀ t : ℕ, Γ.vertexSign (v (k - t)) = 1 := fun t => by
      induction t with
      | zero => simpa using hk
      | succ t ih =>
        have := hback _ ih
        rwa [sub_sub, ← Nat.cast_succ] at this
    have := hsteps (k - l).val
    rwa [ZMod.natCast_zmod_val, sub_sub_cancel] at this
  rcases Int.units_eq_one_or (Γ.vertexSign (v k)) with h | h <;>
    rcases Int.units_eq_one_or (Γ.vertexSign (v l)) with h' | h'
  · rw [h, h']
  · exact (hall k l h).symm ▸ h
  · exact (hall l k h').symm ▸ h' ▸ rfl
  · rw [h, h']

/-- On a sphere a graph with one vertex has a face with a single corner, which represents every
type. -/
private theorem exists_isRepresentedBy_of_card_le_one [Finite V] [NeZero m] [Fintype F]
    {Γ : LabelledGraph V m} {face : V × ZMod m → F} (h : Γ.IsSphereFaceMap face)
    (hV : Nat.card V ≤ 1) (τ : ZMod m → ℤˣ) : ∃ f, Γ.IsRepresentedBy face τ f := by
  classical
  cases nonempty_fintype V
  by_contra! hno
  have hcorners : ∀ f, 2 * Γ.faceEuler face f ≤
      ((Finset.univ.filter fun c => face c = f).card : ℤ) := fun f => by
    have hle := h.faceEuler_le_one f
    rcases hle.lt_or_eq with hlt | heq
    · have := Int.natCast_nonneg (Finset.univ.filter fun c => face c = f).card
      omega
    · have htwo : 1 < (Finset.univ.filter fun c => face c = f).card := by
        by_contra hc
        refine hno f ⟨heq, fun c c' hc' hc'' => ?_⟩
        rw [Finset.card_le_one.1 (not_lt.1 hc) c (by simp [hc']) c' (by simp [hc''])]
      omega
  have hsum := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) => hcorners f
  rw [← Finset.mul_sum, ← Nat.cast_sum,
    ← Finset.card_eq_sum_card_fiberwise fun c _ => Finset.mem_univ (face c)] at hsum
  have hform := h.euler_formula
  rw [Nat.card_eq_fintype_card (α := V × ZMod m), ← Finset.card_univ] at hform
  omega

/-- An unrepresented type forces a Scharlemann cycle.

Route: the pairing, the type and the faces are read with Boolean signs, a single boundary walk of
a disc face being what makes it uniform as soon as it is uniform along its edges; with one position
at a vertex of the second graph a one-cornered disc of the first represents every type, otherwise
`LabelledGraph.Paired.exists_scharlemann_cycle_of_not_uniform` descends from the failing type to
a great web, which contains the cycle. -/
theorem exists_isScharlemannCycle_of_not_isRepresentedBy_proved {V : Type u} {W : Type v}
    {F : Type w} {F' : Type x} [Finite V] [Finite W] [Nonempty W] [Fintype F] [Finite F']
    {m n : ℕ} [NeZero m] [NeZero n] {Γ : LabelledGraph V m} {Γ' : LabelledGraph W n}
    (P : Pairing Γ Γ') (hcard : Nat.card V ≤ n)
    {face : V × ZMod m → F} (hΓ : Γ.IsSphereFaceMap face)
    {face' : W × ZMod n → F'} (hface : Γ'.IsFaceMap face') (hsep : Γ'.CyclesSeparate face')
    (hconn : ∀ c c', Γ'.SameRegion face' ∅ (face' c) (face' c'))
    {τ : ZMod m → ℤˣ} (hτ : Function.Periodic τ P.shift)
    (hrep : ∀ f, ¬ Γ.IsRepresentedBy face τ f) :
    ∃ (p : ℕ) (_ : NeZero p) (v : ZMod p → W) (i : ZMod n),
      Γ'.IsScharlemannCycle face' Set.univ v i := by
  have hn : 1 < n := by
    by_contra hn
    obtain ⟨f, hf⟩ := exists_isRepresentedBy_of_card_le_one hΓ (hcard.trans (not_lt.1 hn)) τ
    exact hrep f hf
  have : Fact (1 < n) := ⟨hn⟩
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card] at hcard
  obtain ⟨p, hp, v, i, hinj, hedge, hbound⟩ :=
    P.toPaired.exists_scharlemann_cycle_of_not_uniform hcard hΓ.toRegions
      (τ := fun j => decide (τ j = 1)) (hτ.comp fun u => decide (u = 1))
      (fun f hf => hrep f ⟨hf.1, fun c c' hc hc' => by
        have := hf.2 c c' hc hc'
        revert this
        simp only [_root_.LabelledGraph.value, _root_.LabelledGraph.ofKnot]
        rcases Int.units_eq_one_or (Γ.vertexSign c.1) with a | a <;>
          rcases Int.units_eq_one_or (Γ.vertexSign c'.1) with b | b <;>
          rcases Int.units_eq_one_or (τ c.2) with e | e <;>
          rcases Int.units_eq_one_or (τ c'.2) with g | g <;> simp [a, b, e, g]⟩)
      (_root_.LabelledGraph.ofKnot_cyclesSeparate hsep)
      (_root_.LabelledGraph.ofKnot_face_side hface)
      (fun c c' => _root_.LabelledGraph.reflTransGen_cross_univ_ofKnot (hconn c c'))
  exact ⟨p, hp, v, i, hp.ne, hface, hinj, fun _ => trivial,
    fun k => vertexSign_eq_of_cycle hface (by simp) hedge hbound k 0, hedge, hbound⟩

end Knot.LabelledGraph
