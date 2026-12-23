/-
Tests for simplicial cochains with local coefficients.
-/
import Canon.Gauge.ReidemeisterTorsion
import Canon.Lemmas.FurtherNotions.SimplicialCocycle
import Canon.Published3.SimplicialComplex.LocalCoefficients
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic

/-!
# Tests for the coboundary with local coefficients

* A system carries the coefficients along an edge by an isomorphism (`carry_bijective`).  If all
  vertices have one group, the systems are the cocycles with values in its group of automorphisms
  (`existsUnique_cocycle`, `existsUnique_system`).
* The coboundary of a coboundary is zero (`localCoboundary_localCoboundary`).
* The values on the edges (`localCoboundary_edge`).
* Agreement with the matrix of the coboundary of a local system of free modules
  (`localCoboundary_eq_mulVec`).
* A circle along which integer coefficients change their sign has no cocycle of degree zero but
  zero (`eq_zero_of_moebius`).
-/

namespace Published3.localCoboundary.Sanity

open Published2

variable {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
  {A : V → Type*} [∀ v, AddCommGroup (A v)]

/-! ### Systems of local coefficients -/

/-- The coefficients are carried compatibly between the vertices of a simplex. -/
theorem carry_carry_of_mem (L : LocalCoefficients K A) {s : Finset V} (hs : s ∈ K.faces)
    {v w x : V} (hv : v ∈ s) (hw : w ∈ s) (hx : x ∈ s) (hvw hwx hvx) (a : A x) :
    L.carry (v := v) (w := w) hvw (L.carry (w := x) hwx a) = L.carry hvx a :=
  L.carry_carry _ _ _ ((K.isRelLowerSet_faces hs).2
    (by simp [Finset.insert_subset_iff, hv, hw, hx]) (by simp)) a

/-- The coefficients are carried along an edge by an isomorphism. -/
theorem carry_bijective (L : LocalCoefficients K A) {v w : V} (h : {v, w} ∈ K.faces) :
    Function.Bijective (L.carry h) := by
  have hK {x : V} (hx : x ∈ ({v, w} : Finset V)) : {x, x} ∈ K.faces :=
    (K.isRelLowerSet_faces h).2 (by simpa using hx) (by simp)
  have h' : {w, v} ∈ K.faces := Finset.pair_comm v w ▸ h
  refine Function.bijective_iff_has_inverse.2 ⟨L.carry h', fun a => ?_, fun a => ?_⟩
  · rw [carry_carry_of_mem L h (by simp) (by simp) (by simp) _ _ (hK (by simp)), L.carry_self]
  · rw [carry_carry_of_mem L h (by simp) (by simp) (by simp) _ _ (hK (by simp)), L.carry_self]

/-- If all vertices have the group `M`, a system of local coefficients is a cocycle with values in
the automorphisms of `M`. -/
theorem existsUnique_cocycle {K : AbstractSimplicialComplex V} {M : Type*} [AddCommGroup M]
    (L : LocalCoefficients K.toPreAbstractSimplicialComplex fun _ => M) :
    ∃! c : SimplicialCocycle K (M ≃ₗ[ℤ] M), ∀ v w (h : {v, w} ∈ K), ∀ a,
      c v w a = L.carry h a := by
  classical
  let z (v w : V) : M ≃ₗ[ℤ] M := if h : {v, w} ∈ K then
    (AddEquiv.ofBijective (L.carry h) (carry_bijective L h)).toIntLinearEquiv else 1
  have hz {v w : V} (h : {v, w} ∈ K) (a : M) : z v w a = L.carry h a := by
    simp only [z, dif_pos h]
    rfl
  refine (existsUnique_congr fun c => forall₂_congr fun v w => forall_congr' fun h => ?_).1
    ((SimplicialCocycle.existsUnique_iff (z := z)).2 fun s hs v hv w hw x hx => ?_)
  · exact DFunLike.ext_iff.trans (forall_congr' fun a => by rw [hz h])
  · have pair {v w} (hv : v ∈ s) (hw : w ∈ s) : {v, w} ∈ K :=
      (K.isRelLowerSet_faces hs).2 (by simp [Finset.insert_subset_iff, hv, hw]) (by simp)
    ext a
    rw [LinearEquiv.mul_apply, hz (pair hv hw), hz (pair hw hx), hz (pair hv hx)]
    exact carry_carry_of_mem L hs hv hw hx _ _ _ a

/-- Every cocycle with values in the automorphisms of `M` belongs to a system of local
coefficients. -/
theorem existsUnique_system {K : AbstractSimplicialComplex V} {M : Type*} [AddCommGroup M]
    (c : SimplicialCocycle K (M ≃ₗ[ℤ] M)) :
    ∃! L : LocalCoefficients K.toPreAbstractSimplicialComplex fun _ => M,
      ∀ v w (h : {v, w} ∈ K), ∀ a, L.carry h a = c v w a := by
  refine ⟨{ carry := fun {v w} _ => (c v w).toLinearMap.toAddMonoidHom
            carry_self := fun {v} _ a => by
              have h : c v v = 1 := c.map_self v
              exact DFunLike.congr_fun h a
            carry_carry := fun {v w x} _ _ _ h a =>
              DFunLike.congr_fun (c.mul_apply h (by simp) (by simp) (by simp)) a },
    fun _ _ _ _ => rfl, fun ⟨f, _, _⟩ hL => ?_⟩
  congr
  ext v w h a
  exact hL v w h a

/-! ### The coboundary -/

/-- The number of elements of `s` less than `w`, without `v`. -/
theorem card_filter_erase {s : Finset V} {v : V} (hv : v ∈ s) (w : V) :
    ((s.erase v).filter (· < w)).card + (if v < w then 1 else 0) = (s.filter (· < w)).card := by
  rw [Finset.filter_erase]
  split_ifs with h
  · exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hv, h⟩)
  · rw [Finset.erase_eq_of_notMem (by simp [h]), add_zero]

/-- The coboundary of a coboundary is zero. -/
theorem localCoboundary_localCoboundary (L : LocalCoefficients K A)
    (c : ∀ s : K.faces, A (greatestVertex K s)) :
    localCoboundary L (localCoboundary L c) = 0 := by
  funext s
  have hs {t : Finset V} (ht : t ⊆ s.1) (h : t.Nonempty) : t ∈ K.faces :=
    (K.isRelLowerSet_faces s.2).2 ht h
  have htop {t : Finset V} (ht : t ⊆ s.1) (h : t.Nonempty) : greatestVertex K ⟨t, hs ht h⟩ ∈ s.1 :=
    ht (t.max'_mem h)
  have hpair {t : Finset V} (ht : t ⊆ s.1) (h : t.Nonempty) :
      {greatestVertex K s, greatestVertex K ⟨t, hs ht h⟩} ∈ K.faces :=
    hs (Finset.insert_subset (s.1.max'_mem _) (Finset.singleton_subset_iff.2 (htop ht h))) (by simp)
  classical
  let G : Finset V → A (greatestVertex K s) := fun t =>
    if h : t ⊆ s.1 ∧ t.Nonempty then L.carry (hpair h.1 h.2) (c ⟨t, hs h.1 h.2⟩) else 0
  have key : localCoboundary L (localCoboundary L c) s = ∑ v ∈ s.1, ∑ w ∈ s.1.erase v,
      (-1 : ℤ) ^ ((s.1.filter (· < v)).card + ((s.1.erase v).filter (· < w)).card) •
        G ((s.1.erase v).erase w) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    split_ifs with h
    · rw [localCoboundary, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hsub : (s.1.erase v).erase w ⊆ s.1 := ((s.1.erase v).erase_subset w).trans
        (s.1.erase_subset v)
      by_cases h' : ((s.1.erase v).erase w).Nonempty
      · rw [dif_pos (show ((faceOpposite K s v h).1.erase w).Nonempty from h'), map_zsmul,
          smul_smul, ← pow_add]
        have hG : G ((s.1.erase v).erase w) = L.carry _ (c ⟨_, hs hsub h'⟩) := dif_pos ⟨hsub, h'⟩
        rw [hG]
        exact congrArg _ (carry_carry_of_mem L s.2 (htop subset_rfl ⟨v, hv⟩)
          (htop (s.1.erase_subset v) h) (htop hsub h') _ _ _ _)
      · rw [dif_neg (show ¬ ((faceOpposite K s v h).1.erase w).Nonempty from h'), map_zero,
          smul_zero, show G _ = 0 from dif_neg fun h => h' h.2, smul_zero]
    · rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty]
  rw [key, Finset.sum_sigma']
  refine Finset.sum_involution (fun x _ => ⟨x.2, x.1⟩) (fun x hx => ?_) (fun x hx _ h => ?_)
    (fun x hx => ?_) fun x hx => rfl
  · obtain ⟨v, w⟩ := x
    obtain ⟨hv, hw⟩ : v ∈ s.1 ∧ w ∈ s.1.erase v := by simpa using hx
    have hwv : w ≠ v := (Finset.mem_erase.1 hw).1
    have e₁ := card_filter_erase hv w
    have e₂ := card_filter_erase (Finset.mem_of_mem_erase hw) v
    dsimp only
    rw [Finset.erase_right_comm, ← add_smul]
    convert zero_smul ℤ _
    rcases lt_or_gt_of_ne hwv with h | h
    · rw [if_neg h.not_gt, add_zero] at e₁
      rw [if_pos h] at e₂
      rw [← e₂, e₁]
      ring
    · rw [if_pos h] at e₁
      rw [if_neg h.not_gt, add_zero] at e₂
      rw [← e₁, e₂]
      ring
  · obtain ⟨v, w⟩ := x
    obtain rfl : w = v := congrArg Sigma.fst h
    simp at hx
  · obtain ⟨hv, hw⟩ : x.1 ∈ s.1 ∧ x.2 ∈ s.1.erase x.1 := by simpa using hx
    simp only [Finset.mem_sigma]
    exact ⟨Finset.mem_of_mem_erase hw, Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hw).1.symm, hv⟩⟩

/-- The coboundary of a cochain of degree zero is the difference of its values at the ends of an
edge, the one at the smaller end being carried to the greater end. -/
theorem localCoboundary_edge {M : Type*} [AddCommGroup M] (L : LocalCoefficients K fun _ => M)
    (c : K.faces → M) {a b : V} (hab : a < b) (h : {a, b} ∈ K.faces) (h' : {b, a} ∈ K.faces)
    (ha : {a} ∈ K.faces) (hb : {b} ∈ K.faces) :
    localCoboundary L c ⟨{a, b}, h⟩ = c ⟨{b}, hb⟩ - L.carry h' (c ⟨{a}, ha⟩) := by
  have ea : faceOpposite K ⟨{a, b}, h⟩ a ⟨b, by simp [hab.ne']⟩ = ⟨{b}, hb⟩ :=
    Subtype.ext (Finset.erase_insert (by simpa using hab.ne))
  have eb : faceOpposite K ⟨{a, b}, h⟩ b ⟨a, by simp [hab.ne]⟩ = ⟨{a}, ha⟩ :=
    Subtype.ext (by
      simp only [faceOpposite]
      rw [Finset.pair_comm, Finset.erase_insert (by simpa using hab.ne')])
  have hg : greatestVertex K ⟨{a, b}, h⟩ = b :=
    (Finset.isGreatest_max' _ _).unique ⟨by simp, by simp [upperBounds, hab.le]⟩
  have key {v w v' w' : V} (hv : v = v') (hw : w = w') (h1 : {v, w} ∈ K.faces)
      (h2 : {v', w'} ∈ K.faces) (x : M) : L.carry h1 x = L.carry h2 x := by
    subst hv hw
    rfl
  have fa : ({a, b} : Finset V).filter (· < a) = ∅ := by
    simp [Finset.filter_insert, Finset.filter_singleton, hab.not_gt]
  have fb : ({a, b} : Finset V).filter (· < b) = {a} := by
    simp [Finset.filter_insert, Finset.filter_singleton, hab]
  rw [localCoboundary, Finset.sum_pair hab.ne, dif_pos ⟨b, by simp [hab.ne']⟩,
    dif_pos ⟨a, by simp [hab.ne]⟩, fa, fb,
    key hg (show greatestVertex K _ = b by rw [ea]; exact Finset.max'_singleton b) _
      (by simpa using hb), L.carry_self,
    key hg (show greatestVertex K _ = a by rw [eb]; exact Finset.max'_singleton a) _ h', ea, eb]
  simp [sub_eq_add_neg]

open Gauge.IsReidemeisterTorsion in
/-- **Agreement with the matrix of the coboundary.**  Let the groups of coefficients be `R ^ r` and
let matrices carry them.  The coboundary of a cochain of degree `q` is the product of the matrix
`Gauge.IsReidemeisterTorsion.coboundary` with the vector of the values of the cochain. -/
theorem localCoboundary_eq_mulVec {N r q : ℕ} {R : Type*} [CommRing R]
    {K : PreAbstractSimplicialComplex (Fin N)} {F : Finset (Finset (Fin N))}
    (hF : ∀ s, s ∈ F ↔ s ∈ K.faces) (L : LocalCoefficients K fun _ => Fin r → R)
    {g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) R}
    (hg : ∀ s t : K.faces, s.1 ⊆ t.1 → ∀ h a,
      L.carry (v := greatestVertex K t) (w := greatestVertex K s) h a = (g s.1 t.1).mulVec a)
    (c : K.faces → Fin r → R) (s : Face F (q + 1)) (j : Fin r) :
    localCoboundary L c ⟨s.1, (hF _).1 s.2.1⟩ j =
      (coboundary F g (q + 1) q).mulVec (fun b => c ⟨b.1.1, (hF _).1 b.1.2.1⟩ b.2) (s, j) := by
  have hne : ∀ v ∈ s.1, (s.1.erase v).Nonempty := fun v hv => by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hv, s.2.2]
    omega
  rw [localCoboundary, Finset.sum_apply, Matrix.mulVec, dotProduct]
  simp only [coboundary, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hv' : s.1.erase v ∈ F ∧ (s.1.erase v).card = q + 1 :=
    ⟨(hF _).2 ((K.isRelLowerSet_faces ((hF _).1 s.2.1)).2 (s.1.erase_subset v) (hne v hv)), by
      rw [Finset.card_erase_of_mem hv, s.2.2, Nat.add_sub_cancel]⟩
  rw [dif_pos (hne v hv), Fintype.sum_prod_type, Finset.sum_eq_single ⟨s.1.erase v, hv'⟩]
  · rw [hg (faceOpposite K ⟨s.1, (hF _).1 s.2.1⟩ v (hne v hv)) ⟨s.1, (hF _).1 s.2.1⟩
      (s.1.erase_subset v), Pi.smul_apply, Matrix.mulVec, dotProduct, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => (?_ : _ = _).trans (if_pos rfl).symm
    rw [zsmul_eq_mul, ← mul_assoc]
    push_cast
    rfl
  · intro b _ hb
    refine Finset.sum_eq_zero fun i _ => if_neg fun h => hb (Subtype.ext h)
  · exact fun h => absurd (Finset.mem_univ _) h

/-! ### A circle with twisted coefficients -/

/-- The boundary of a triangle, a circle with three vertices. -/
def circle : PreAbstractSimplicialComplex (Fin 3) where
  faces := {s | s.Nonempty ∧ s ≠ Finset.univ}
  isRelLowerSet_faces := fun _ ⟨hs, hs'⟩ => ⟨hs, fun _ hts ht =>
    ⟨ht, fun h => hs' (Finset.univ_subset_iff.1 (h ▸ hts))⟩⟩

/-- The sign changes between the vertices `0` and `2`. -/
def sign (v w : Fin 3) : ℤ :=
  if v = 2 ∧ w = 0 ∨ v = 0 ∧ w = 2 then -1 else 1

/-- The coefficients `ℤ` on the circle that change their sign between the vertices `0` and `2`. -/
def moebius : LocalCoefficients circle fun _ => ℤ where
  carry {v w} _ := AddMonoidHom.mulLeft (sign v w)
  carry_self {v} _ a := by
    have h : ∀ v, sign v v = 1 := by decide
    simp [h v]
  carry_carry {v w x} _ _ _ h a := by
    have key : ∀ v w x : Fin 3, ({v, w, x} : Finset (Fin 3)) ≠ Finset.univ →
      sign v w * sign w x = sign v x := by decide
    simp [← mul_assoc, key v w x h.2]

/-- On a circle along which the coefficients change their sign, the only cocycle of degree zero is
zero. -/
theorem eq_zero_of_moebius (c : circle.faces → ℤ)
    (hc : ∀ s : circle.faces, s.1.card = 2 → localCoboundary moebius c s = 0)
    (s : circle.faces) (hs : s.1.card = 1) : c s = 0 := by
  have hv : ∀ v : Fin 3, {v} ∈ circle.faces := fun v => ⟨by simp, by revert v; decide⟩
  have he : ∀ v w : Fin 3, {v, w} ∈ circle.faces := fun v w => ⟨by simp, by revert v w; decide⟩
  have h01 := hc ⟨_, he 0 1⟩ rfl
  have h12 := hc ⟨_, he 1 2⟩ rfl
  have h02 := hc ⟨_, he 0 2⟩ rfl
  rw [localCoboundary_edge _ _ (by decide) _ (he _ _) (hv _) (hv _)] at h01 h12 h02
  have e₁ : c ⟨{1}, hv 1⟩ - c ⟨{0}, hv 0⟩ = 0 := by simpa [moebius, sign] using h01
  have e₂ : c ⟨{2}, hv 2⟩ - c ⟨{1}, hv 1⟩ = 0 := by simpa [moebius, sign] using h12
  have e₃ : c ⟨{2}, hv 2⟩ + c ⟨{0}, hv 0⟩ = 0 := by simpa [moebius, sign] using h02
  obtain ⟨v, hv'⟩ := Finset.card_eq_one.1 hs
  obtain rfl : s = ⟨{v}, hv v⟩ := Subtype.ext hv'
  have h₃ : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2 := by decide
  obtain rfl | rfl | rfl := h₃ v
  all_goals omega

end Published3.localCoboundary.Sanity
