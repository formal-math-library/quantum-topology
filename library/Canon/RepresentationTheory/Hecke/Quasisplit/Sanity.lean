import Canon.RepresentationTheory.Hecke.Quasisplit
import Canon.RepresentationTheory.Hecke.Cells.Constructible
import Canon.GroupTheory.Coxeter.Examples
import Canon.GroupTheory.Coxeter.Graph
import Canon.GroupTheory.Coxeter.LongestElement.Sanity
import Canon.Lemmas.ComplementaryLemmas.Coxeter.ParabolicLongest

namespace Given_057d8736

namespace GivenExample

def target : Prop :=
    ∃ (B : Type)
      (W : Type)
      (inst2 : Group.{0} W)
      (M : CoxeterMatrix.{0} B)
      (cs : CoxeterSystem.{0, 0} M W)
      (L : W → Nat)
      (s : CoxeterSystem.QuasisplitData.{0, 0} cs L),
      Nontrivial.{0} B ∧
      Nontrivial.{0} W ∧
      Nontrivial.{0} (CoxeterSystem.QuasisplitData.Btilde.{0, 0} s) ∧
      Nontrivial.{0} (CoxeterSystem.QuasisplitData.Wtilde.{0, 0} s) ∧
      (letI := s.group
       s.ι ≠ 1 ∧ ∃ (i : s.Btilde), s.ι (s.cstilde.simple i) ≠ s.cstilde.simple i) ∧
      (∃ (w : W), L w ≠ cs.length w) ∧
      (∃ (i : s.Btilde) (j : s.Btilde), 3 ≤ s.Mtilde i j)

end GivenExample

namespace GivenExample
namespace Sol

/-- The Coxeter matrix of type `A₂`. -/
def M : CoxeterMatrix (Fin 2) where
  M := Matrix.of fun i j => if i = j then 1 else 3
  isSymm := by decide
  diagonal := by decide
  off_diagonal := by
    intro i i' h
    simp [h]

/-- The Coxeter matrix of type `A₂ × A₂`. -/
def Mt : CoxeterMatrix (Bool × Fin 2) where
  M := Matrix.of fun x y => if x.1 = y.1 then M x.2 y.2 else 2
  isSymm := by decide
  diagonal := by decide
  off_diagonal := by
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    by_cases hab : a = b
    · subst hab
      have hij : i ≠ j := fun hij => h (by rw [hij])
      simpa using M.off_diagonal i j hij
    · simp [hab]

theorem Mt_apply (x y : Bool × Fin 2) : Mt x y = if x.1 = y.1 then M x.2 y.2 else 2 := rfl

/-- The Coxeter group of type `A₂`. -/
abbrev G : Type := M.Group

/-- Its Coxeter system. -/
def cs : CoxeterSystem M G := M.toCoxeterSystem

/-- The images of the simple reflections in `S₃`. -/
def perm : Fin 2 → Equiv.Perm (Fin 3) := fun i => if i = 0 then Equiv.swap 0 1 else Equiv.swap 1 2

theorem perm_liftable : M.IsLiftable perm := by
  intro i j
  revert i j
  decide

theorem perm_injective : Function.Injective perm := by
  decide

/-- The homomorphism to `S₃`. -/
def toPerm : G →* Equiv.Perm (Fin 3) := cs.lift ⟨perm, perm_liftable⟩

theorem toPerm_simple (i : Fin 2) : toPerm (cs.simple i) = perm i :=
  cs.lift_apply_simple perm_liftable i

theorem simple_injective : Function.Injective cs.simple := by
  intro i j h
  apply perm_injective
  rw [← toPerm_simple, ← toPerm_simple, h]

theorem simple_ne_one (i : Fin 2) : cs.simple i ≠ 1 := by
  intro h
  have h1 := cs.length_simple i
  rw [h, cs.length_one] at h1
  exact absurd h1 (by decide)

/-- The images of the simple reflections of `A₂ × A₂` in `G × G`. -/
def f : Bool × Fin 2 → G × G := fun x => if x.1 then (1, cs.simple x.2) else (cs.simple x.2, 1)

theorem f_false (i : Fin 2) : f (false, i) = (cs.simple i, 1) := rfl

theorem f_true (i : Fin 2) : f (true, i) = (1, cs.simple i) := rfl

theorem f_liftable : Mt.IsLiftable f := by
  rintro ⟨a, i⟩ ⟨b, j⟩
  cases a <;> cases b <;>
    simp [f_false, f_true, Mt_apply, Prod.ext_iff, cs.simple_mul_simple_pow]

/-- The homomorphism from the Coxeter group of `A₂ × A₂` to `G × G`. -/
def phi : Mt.Group →* G × G := Mt.toCoxeterSystem.lift ⟨f, f_liftable⟩

theorem phi_simple (x : Bool × Fin 2) : phi (Mt.simple x) = f x :=
  Mt.toCoxeterSystem.lift_apply_simple f_liftable x

theorem g_liftable (a : Bool) : M.IsLiftable (fun i => Mt.simple (a, i)) := by
  intro i j
  have h := Mt.toCoxeterSystem.simple_mul_simple_pow (a, i) (a, j)
  simpa [Mt_apply] using h

/-- The two homomorphisms from `G` to the Coxeter group of `A₂ × A₂`. -/
def psi (a : Bool) : G →* Mt.Group := cs.lift ⟨fun i => Mt.simple (a, i), g_liftable a⟩

theorem psi_simple (a : Bool) (i : Fin 2) : psi a (cs.simple i) = Mt.simple (a, i) :=
  cs.lift_apply_simple (g_liftable a) i

theorem simple_comm (i j : Fin 2) : Commute (Mt.simple (false, i)) (Mt.simple (true, j)) := by
  have h := Mt.toCoxeterSystem.simple_mul_simple_pow (false, i) (true, j)
  have h1 := Mt.toCoxeterSystem.inv_simple (false, i)
  have h2 := Mt.toCoxeterSystem.inv_simple (true, j)
  simp only [CoxeterMatrix.toCoxeterSystem_simple] at h h1 h2
  have h3 : Mt (false, i) (true, j) = 2 := rfl
  rw [h3, pow_two] at h
  have h4 := eq_inv_of_mul_eq_one_left h
  rw [mul_inv_rev, h1, h2] at h4
  exact h4

theorem psi_comm (g h : G) : Commute (psi false g) (psi true h) := by
  refine cs.simple_induction (p := fun g => Commute (psi false g) (psi true h)) g ?_ ?_ ?_
  · intro i
    refine cs.simple_induction (p := fun h => Commute (psi false (cs.simple i)) (psi true h)) h
      ?_ ?_ ?_
    · intro j
      rw [psi_simple, psi_simple]
      exact simple_comm i j
    · rw [map_one]
      exact Commute.one_right _
    · intro w w' hw hw'
      rw [map_mul]
      exact hw.mul_right hw'
  · rw [map_one]
    exact Commute.one_left _
  · intro w w' hw hw'
    rw [map_mul]
    exact hw.mul_left hw'

/-- The homomorphism from `G × G` to the Coxeter group of `A₂ × A₂`. -/
def psiProd : G × G →* Mt.Group where
  toFun p := psi false p.1 * psi true p.2
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    exact (psi_comm q.1 p.2).mul_mul_mul_comm _ _

theorem psiProd_apply (p : G × G) : psiProd p = psi false p.1 * psi true p.2 := rfl

theorem phi_psi (a : Bool) (g : G) : phi (psi a g) = if a then (1, g) else (g, 1) := by
  cases a
  · have h : phi.comp (psi false) = MonoidHom.inl G G := by
      apply cs.ext_simple
      intro i
      rw [MonoidHom.comp_apply, psi_simple, phi_simple, f_false, MonoidHom.inl_apply]
    have h' := DFunLike.congr_fun h g
    simpa using h'
  · have h : phi.comp (psi true) = MonoidHom.inr G G := by
      apply cs.ext_simple
      intro i
      rw [MonoidHom.comp_apply, psi_simple, phi_simple, f_true, MonoidHom.inr_apply]
    have h' := DFunLike.congr_fun h g
    simpa using h'

theorem phi_comp_psiProd : phi.comp psiProd = MonoidHom.id (G × G) := by
  ext p
  · simp [psiProd_apply, phi_psi]
  · simp [psiProd_apply, phi_psi]

theorem psiProd_comp_phi : psiProd.comp phi = MonoidHom.id Mt.Group := by
  apply Mt.toCoxeterSystem.ext_simple
  rintro ⟨a, i⟩
  rw [CoxeterMatrix.toCoxeterSystem_simple, MonoidHom.comp_apply, phi_simple, psiProd_apply]
  cases a
  · rw [f_false]
    simp [psi_simple]
  · rw [f_true]
    simp [psi_simple]

/-- The isomorphism between the Coxeter group of `A₂ × A₂` and `G × G`. -/
def e : Mt.Group ≃* G × G := MonoidHom.toMulEquiv phi psiProd psiProd_comp_phi phi_comp_psiProd

theorem e_apply (w : Mt.Group) : e w = phi w := rfl

/-- The Coxeter system of type `A₂ × A₂` on `G × G`. -/
def cst : CoxeterSystem Mt (G × G) := Mt.toCoxeterSystem.map e

theorem cst_simple (x : Bool × Fin 2) : cst.simple x = f x := by
  unfold cst
  rw [CoxeterSystem.map_simple, CoxeterMatrix.toCoxeterSystem_simple, e_apply, phi_simple]

theorem cst_simple_false (i : Fin 2) : cst.simple (false, i) = (cs.simple i, 1) := by
  rw [cst_simple, f_false]

theorem cst_simple_true (i : Fin 2) : cst.simple (true, i) = (1, cs.simple i) := by
  rw [cst_simple, f_true]

/-- The automorphism of `G × G` swapping the two factors. -/
def iota : MulAut (G × G) := MulEquiv.prodComm

theorem iota_apply (p : G × G) : iota p = (p.2, p.1) := rfl

theorem iota_f (x : Bool × Fin 2) : iota (f x) = f (!x.1, x.2) := by
  obtain ⟨a, i⟩ := x
  cases a <;> rfl

theorem iota_sq : iota ^ 2 = 1 := by
  ext p <;> rfl

theorem iota_isDiagramAutomorphism : cst.IsDiagramAutomorphism iota := by
  refine ⟨?_, 2, by decide, iota_sq⟩
  ext w
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨(!x.1, x.2), by rw [cst_simple, cst_simple, iota_f]⟩
  · rintro ⟨x, rfl⟩
    refine ⟨cst.simple (!x.1, x.2), ⟨_, rfl⟩, ?_⟩
    rw [cst_simple, cst_simple, iota_f]
    simp

theorem mem_fixed (p : G × G) : p ∈ CoxeterSystem.fixedSubgroup iota ↔ p.2 = p.1 := by
  constructor
  · intro h
    have h' : iota p = p := h
    rw [iota_apply] at h'
    exact congrArg Prod.fst h'
  · intro h
    show iota p = p
    rw [iota_apply]
    exact Prod.ext h h.symm

/-- The identification of `G` with the fixed subgroup of `iota`. -/
def equiv : G ≃* CoxeterSystem.fixedSubgroup iota where
  toFun g := ⟨(g, g), (mem_fixed (g, g)).2 rfl⟩
  invFun w := w.1.1
  left_inv g := rfl
  right_inv w := by
    apply Subtype.ext
    exact Prod.ext rfl ((mem_fixed w.1).1 w.2).symm
  map_mul' g h := rfl

theorem iota_zpow (n : ℤ) : iota ^ n = 1 ∨ iota ^ n = iota := by
  have h2 : iota ^ (2 : ℤ) = 1 := by
    have := iota_sq
    exact_mod_cast this
  rcases Int.emod_two_eq_zero_or_one n with h | h
  · left
    have hn : n = 2 * (n / 2) := by omega
    rw [hn, zpow_mul, h2, one_zpow]
  · right
    have hn : n = 2 * (n / 2) + 1 := by omega
    rw [hn, zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]

theorem f_injective : Function.Injective f := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  cases a <;> cases b
  · rw [f_false, f_false] at h
    have h' := simple_injective (congrArg Prod.fst h)
    rw [h']
  · rw [f_false, f_true] at h
    exact absurd (congrArg Prod.fst h) (simple_ne_one i)
  · rw [f_true, f_false] at h
    exact absurd (congrArg Prod.snd h) (simple_ne_one i)
  · rw [f_true, f_true] at h
    have h' := simple_injective (congrArg Prod.snd h)
    rw [h']

/-- The orbit of `iota` on the simple reflections through the index `i`. -/
def pair (i : Fin 2) : Set (Bool × Fin 2) := {(false, i), (true, i)}

theorem orbit_eq (x : Bool × Fin 2) :
    {j | ∃ n : ℤ, (iota ^ n) (cst.simple x) = cst.simple j} = pair x.2 := by
  obtain ⟨a, i⟩ := x
  ext y
  simp only [Set.mem_ofPred_eq, pair, Set.mem_insert_iff, Set.mem_singleton_iff, cst_simple]
  constructor
  · rintro ⟨n, hn⟩
    rcases iota_zpow n with h | h
    · rw [h, MulAut.one_apply] at hn
      have := f_injective hn
      subst this
      cases a
      · left; rfl
      · right; rfl
    · rw [h, iota_f] at hn
      have := f_injective hn
      subst this
      cases a
      · right; rfl
      · left; rfl
  · rintro (rfl | rfl)
    · cases a
      · exact ⟨0, by simp⟩
      · exact ⟨1, by rw [zpow_one, iota_f]; rfl⟩
    · cases a
      · exact ⟨1, by rw [zpow_one, iota_f]; rfl⟩
      · exact ⟨0, by simp⟩

/-- The subgroup `{1, sᵢ}` of `G`. -/
def H (i : Fin 2) : Subgroup G where
  carrier := {1, cs.simple i}
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  one_mem' := by simp
  inv_mem' := by
    rintro a (rfl | rfl) <;> simp

theorem mem_H (i : Fin 2) (g : G) : g ∈ H i ↔ g = 1 ∨ g = cs.simple i := Iff.rfl

theorem parabolic_le (i : Fin 2) : cst.parabolicSubgroup (pair i) ≤ (H i).prod (H i) := by
  unfold CoxeterSystem.parabolicSubgroup
  rw [Subgroup.closure_le]
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_prod, cst_simple]
  rcases hx with rfl | rfl
  · rw [f_false]
    exact ⟨Or.inr rfl, Or.inl rfl⟩
  · rw [f_true]
    exact ⟨Or.inl rfl, Or.inr rfl⟩

theorem mem_parabolic_cases (i : Fin 2) (w : G × G) (hw : w ∈ cst.parabolicSubgroup (pair i)) :
    w = 1 ∨ w = cst.simple (false, i) ∨ w = cst.simple (true, i) ∨
      w = (cs.simple i, cs.simple i) := by
  have h := parabolic_le i hw
  rw [Subgroup.mem_prod, mem_H, mem_H] at h
  obtain ⟨a, b⟩ := w
  rcases h with ⟨rfl | rfl, rfl | rfl⟩
  · left; rfl
  · right; right; left; rw [cst_simple_true]
  · right; left; rw [cst_simple_false]
  · right; right; right; rfl

theorem parabolic_finite (i : Fin 2) : Finite (cst.parabolicSubgroup (pair i)) := by
  have hfin : ({1, cst.simple (false, i), cst.simple (true, i), (cs.simple i, cs.simple i)} :
      Set (G × G)).Finite := by simp
  have hsub : (cst.parabolicSubgroup (pair i) : Set (G × G)) ⊆
      {1, cst.simple (false, i), cst.simple (true, i), (cs.simple i, cs.simple i)} := by
    intro w hw
    rcases mem_parabolic_cases i w hw with h | h | h | h
    · left; exact h
    · right; left; exact h
    · right; right; left; exact h
    · right; right; right; exact h
  exact (hfin.subset hsub).to_subtype

theorem diag_eq (i : Fin 2) :
    ((cs.simple i, cs.simple i) : G × G) = cst.simple (false, i) * cst.simple (true, i) := by
  rw [cst_simple_false, cst_simple_true]
  simp

theorem diag_mem (i : Fin 2) :
    ((cs.simple i, cs.simple i) : G × G) ∈ cst.parabolicSubgroup (pair i) := by
  rw [diag_eq]
  unfold CoxeterSystem.parabolicSubgroup
  apply Subgroup.mul_mem
  · exact Subgroup.subset_closure ⟨(false, i), Or.inl rfl, rfl⟩
  · exact Subgroup.subset_closure ⟨(true, i), Or.inr rfl, rfl⟩

theorem length_diag (i : Fin 2) : cst.length (cs.simple i, cs.simple i) = 2 := by
  rw [diag_eq]
  rcases cst.length_mul_simple (cst.simple (false, i)) (true, i) with h | h
  · rw [h, cst.length_simple]
  · rw [cst.length_simple] at h
    have h0 : cst.length (cst.simple (false, i) * cst.simple (true, i)) = 0 := by omega
    rw [cst.length_eq_zero_iff, ← diag_eq] at h0
    exact absurd (congrArg Prod.fst h0) (simple_ne_one i)

theorem longest_eq (i : Fin 2) (I : Set (Bool × Fin 2)) (hI : I = pair i)
    (hfin : Finite (cst.parabolicSubgroup I)) :
    cst.parabolicLongestElement I hfin = (cs.simple i, cs.simple i) := by
  subst hI
  refine (ComplementaryLemmas.Coxeter.eq_parabolicLongestElement cst hfin (diag_mem i) fun j hj => ?_).symm
  rw [CoxeterSystem.IsLeftDescent, length_diag]
  rcases hj with rfl | rfl
  · rw [diag_eq, cst.simple_mul_simple_cancel_left, cst.length_simple]
    norm_num
  · rw [cst_simple_true, Prod.mk_mul_mk, one_mul, cs.simple_mul_simple_self, ← cst_simple_false,
      cst.length_simple]
    norm_num

theorem range_simple :
    Set.range (fun i ↦ (equiv (cs.simple i) : G × G)) =
      {w | ∃ (I : Set (Bool × Fin 2)) (hI : I ∈ cst.finiteOrbitParabolics iota),
        w = cst.parabolicLongestElement I hI.2} := by
  ext w
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨pair i, ⟨⟨(false, i), (orbit_eq (false, i)).symm⟩, parabolic_finite i⟩, ?_⟩
    show (cs.simple i, cs.simple i) = _
    rw [longest_eq i (pair i) rfl]
  · rintro ⟨I, ⟨⟨x, hx⟩, hfin⟩, rfl⟩
    have hI : I = pair x.2 := hx.trans (orbit_eq x)
    rw [longest_eq x.2 I hI]
    exact ⟨x.2, rfl⟩

/-- The weight function. -/
noncomputable def L : G → ℕ := fun g => cst.length (g, g)

/-- The quasisplit data. -/
noncomputable def data : CoxeterSystem.QuasisplitData cs L where
  Btilde := Bool × Fin 2
  Wtilde := G × G
  group := inferInstance
  Mtilde := Mt
  cstilde := cst
  finite := inferInstance
  ι := iota
  isDiagramAutomorphism := iota_isDiagramAutomorphism
  equiv := equiv
  range_simple := range_simple
  weight := fun _ => rfl

theorem nontrivial_G : Nontrivial G := ⟨⟨cs.simple 0, 1, simple_ne_one 0⟩⟩

theorem iota_moves : iota (cst.simple (false, 0)) ≠ cst.simple (false, 0) := by
  rw [cst_simple, iota_f]
  intro h
  have := f_injective h
  exact absurd (congrArg Prod.fst this) (by decide)

theorem iota_ne_one : iota ≠ 1 := by
  intro h
  apply iota_moves
  rw [h]
  rfl

theorem L_ne : L (cs.simple 0) ≠ cs.length (cs.simple 0) := by
  rw [cs.length_simple]
  unfold L
  rw [length_diag]
  decide

end Sol

theorem solution : GivenExample.target := by
  have := Sol.nontrivial_G
  exact ⟨Fin 2, Sol.G, inferInstance, Sol.M, Sol.cs, Sol.L, Sol.data, inferInstance, Sol.nontrivial_G,
    (inferInstance : Nontrivial (Bool × Fin 2)), (inferInstance : Nontrivial (Sol.G × Sol.G)),
    ⟨Sol.iota_ne_one, ⟨(false, 0), Sol.iota_moves⟩⟩, ⟨Sol.cs.simple 0, Sol.L_ne⟩,
    ⟨(false, 0), (false, 1), by decide⟩⟩

end GivenExample

end Given_057d8736

noncomputable section

open LaurentPolynomial

namespace CoxeterSystem

section General

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The identity is a diagram automorphism. -/
theorem isDiagramAutomorphism_one : cs.IsDiagramAutomorphism 1 :=
  ⟨by simp only [MulAut.one_apply, MulAut.coe_one, Set.image_id_eq, id_eq], 1, one_pos,
    pow_one 1⟩

/-- The inverse of a diagram automorphism is a diagram automorphism. -/
theorem IsDiagramAutomorphism.inv {ι : MulAut W} (h : cs.IsDiagramAutomorphism ι) :
    cs.IsDiagramAutomorphism ι⁻¹ := by
  obtain ⟨h1, n, hn, hpow⟩ := h
  refine ⟨?_, n, hn, by rw [inv_pow, hpow, inv_one]⟩
  conv_lhs => rw [← h1]
  rw [Set.image_image]
  simp only [MulAut.inv_apply, MulEquiv.symm_apply_apply, Set.image_id']

/-- `L = l̃|_W` is additive on length-additive products of `W̃`. -/
theorem quasisplitWeight_mul {ι : MulAut W} (x y : fixedSubgroup ι)
    (h : cs.length ((x : W) * y) = cs.length x + cs.length y) :
    cs.quasisplitWeight ι (x * y) = cs.quasisplitWeight ι x + cs.quasisplitWeight ι y := h

/-- `L(x) = 0` only for `x = 1`: the weight vanishes exactly at the identity of `W̃^ι`. -/
theorem quasisplitWeight_eq_zero_iff {ι : MulAut W} (x : fixedSubgroup ι) :
    cs.quasisplitWeight ι x = 0 ↔ x = 1 := by
  rw [quasisplitWeight, length_eq_zero_iff, OneMemClass.coe_eq_one]

/-- `𝐖 = W` for `J = ∅`. -/
theorem relativeWeylGroup_empty : cs.relativeWeylGroup ∅ = Set.univ := by
  ext w
  simp only [relativeWeylGroup, parabolicSubgroup, Set.image_empty, Subgroup.closure_empty,
    Subgroup.mem_bot, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  refine ⟨Subgroup.mem_normalizer_iff.2 fun h ↦ ?_, fun x hx ↦ by
    simp only [hx, mul_one, le_refl]⟩
  simp only [Subgroup.mem_bot, conj_eq_one_iff]

/-- `𝐖 = {1}` for `J = S`. -/
theorem relativeWeylGroup_univ : cs.relativeWeylGroup Set.univ = {1} := by
  ext w
  simp only [relativeWeylGroup, parabolicSubgroup, Set.image_univ,
    cs.subgroup_closure_range_simple, Subgroup.mem_top, true_implies, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, h⟩
    simpa using h w⁻¹
  · rintro rfl
    exact ⟨Subgroup.one_mem _, fun x ↦ by simp only [length_one, one_mul, zero_le]⟩

/-- Elements of `𝐖` are also minimal in their right coset `W_J w`: `𝐖 ⊆ ᴶW`. -/
theorem relativeWeylGroup_subset_minRightCosetReps (J : Set B) :
    cs.relativeWeylGroup J ⊆ cs.minRightCosetReps J := by
  rintro w ⟨hn, hmin⟩ x hx
  have hx' : w⁻¹ * x * w ∈ cs.parabolicSubgroup J := (Subgroup.mem_normalizer_iff''.1 hn x).1 hx
  simpa [mul_assoc] using hmin _ hx'

/-- For `u = 1`, `W^u = 𝐖`. -/
theorem relativeFixedWeylGroup_one (J : Set B) :
    cs.relativeFixedWeylGroup 1 J = cs.relativeWeylGroup J :=
  Set.inter_eq_left.2 fun _ _ ↦ rfl

/-- For `J = ∅`, `W^u` is the fixed subgroup `W^u` of `u` on `W`. -/
theorem relativeFixedWeylGroup_empty (u : MulAut W) :
    cs.relativeFixedWeylGroup u ∅ = fixedSubgroup u := by
  rw [relativeFixedWeylGroup, relativeWeylGroup_empty, Set.univ_inter]

/-- For `J = S`, `W^u = {1}`. -/
theorem relativeFixedWeylGroup_univ (u : MulAut W) :
    cs.relativeFixedWeylGroup u Set.univ = {1} := by
  rw [relativeFixedWeylGroup, relativeWeylGroup_univ]
  exact Set.inter_eq_left.2 (Set.singleton_subset_iff.2 (Subgroup.one_mem _))

/-- There are no orbits on `S − S = ∅`. -/
theorem relativeSimpleOrbits_univ (u : MulAut W) : cs.relativeSimpleOrbits u Set.univ = ∅ := by
  simp only [relativeSimpleOrbits, Set.mem_univ, not_true_eq_false, false_and, exists_false,
    Set.ofPred_false]

/-- The orbit of `i ∉ J` is an orbit on `S − J`, and contains `i`. -/
theorem orbit_mem_relativeSimpleOrbits (u : MulAut W) {J : Set B} {i : B} (hi : i ∉ J) :
    ∃ k ∈ cs.relativeSimpleOrbits u J, i ∈ k :=
  ⟨_, ⟨i, hi, rfl⟩, 0, by simp only [zpow_ofNat, pow_zero, MulAut.one_apply]⟩

/-- If `W` is finite and `u(S) = S`, then `J = S` is `u`-excellent (`K = ∅`). -/
theorem isExcellent_univ [Finite W] {u : MulAut W}
    (hu : u '' Set.range cs.simple = Set.range cs.simple) : cs.IsExcellent u Set.univ where
  image_range_simple := hu
  image_simple := by rw [Set.image_univ, hu]
  finite := inferInstance
  conj_longest k hk := by
    rw [relativeSimpleOrbits_univ] at hk
    exact absurd hk (Set.notMem_empty k)

/-- If `u(S) = S`, then `J = ∅` is `u`-excellent. -/
theorem isExcellent_empty {u : MulAut W}
    (hu : u '' Set.range cs.simple = Set.range cs.simple) : cs.IsExcellent u ∅ where
  image_range_simple := hu
  image_simple := by rw [Set.image_empty, Set.image_empty]
  finite := by
    rw [parabolicSubgroup, Set.image_empty, Subgroup.closure_empty]
    infer_instance
  conj_longest _ _ _ := by rw [Set.image_empty, Set.image_empty]

/-- If `J` is `u`-excellent, then `w₀^{J∪k}` normalises `W_J` for every `k ∈ K`. -/
theorem IsExcellent.mem_normalizer {u : MulAut W} {J : Set B} (h : cs.IsExcellent u J)
    {k : Set B} (hk : k ∈ cs.relativeSimpleOrbits u J)
    (hfin : Finite (cs.parabolicSubgroup (J ∪ k))) :
    cs.parabolicLongestElement (J ∪ k) hfin ∈
      Subgroup.normalizer (cs.parabolicSubgroup J : Set W) := by
  suffices ∀ g : W, MulAut.conj g '' (cs.simple '' J) = cs.simple '' J →
      g ∈ Subgroup.normalizer (cs.parabolicSubgroup J : Set W) from
    this _ (h.conj_longest k hk hfin)
  intro g himg
  have key : ∀ a : W, (∀ x ∈ cs.simple '' J, a * x * a⁻¹ ∈ cs.simple '' J) →
      ∀ y ∈ cs.parabolicSubgroup J, a * y * a⁻¹ ∈ cs.parabolicSubgroup J := by
    intro a ha y hy
    have hle : cs.parabolicSubgroup J ≤
        (cs.parabolicSubgroup J).comap (MulAut.conj a).toMonoidHom :=
      (Subgroup.closure_le _).2 fun x hx ↦ Subgroup.subset_closure (ha x hx)
    simpa [MulAut.conj_apply] using hle hy
  have hg : ∀ x ∈ cs.simple '' J, g * x * g⁻¹ ∈ cs.simple '' J := fun x hx ↦ by
    rw [← himg]; exact ⟨x, hx, MulAut.conj_apply g x⟩
  have hg' : ∀ x ∈ cs.simple '' J, g⁻¹ * x * g⁻¹⁻¹ ∈ cs.simple '' J := fun x hx ↦ by
    rw [← himg] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa [MulAut.conj_apply, mul_assoc] using hy
  refine Subgroup.mem_normalizer_iff.2 fun y ↦ ⟨key g hg y, fun hy ↦ ?_⟩
  simpa [mul_assoc] using key g⁻¹ hg' _ hy

/-- In the quasisplit case `L(s) ≥ 1` for every simple reflection `s` of `W`. -/
theorem QuasisplitData.one_le_weight_simple {B W : Type*} [Group W] {M : CoxeterMatrix B}
    {cs : CoxeterSystem M W} {L : W → ℕ} (d : cs.QuasisplitData L) (i : B) :
    1 ≤ L (cs.simple i) := by
  rw [d.weight, quasisplitWeight, Nat.one_le_iff_ne_zero, Ne, length_eq_zero_iff]
  intro h
  have h1 : d.equiv (cs.simple i) = 1 := Subtype.ext h
  rw [map_eq_one_iff _ d.equiv.injective] at h1
  have := cs.length_simple i
  rw [h1, length_one] at this
  exact absurd this (by norm_num)

/-- In the quasisplit case `L(1) = 0`. -/
theorem QuasisplitData.weight_one {B W : Type*} [Group W] {M : CoxeterMatrix B}
    {cs : CoxeterSystem M W} {L : W → ℕ} (d : cs.QuasisplitData L) : L 1 = 0 := by
  rw [d.weight, quasisplitWeight, map_one]
  exact d.cstilde.length_one

end General

/-- The Coxeter matrix of `A₁ × A₁`. -/
abbrev a1a1 : CoxeterMatrix (Fin 2) := CoxeterMatrix.dihedral 2 le_rfl

/-- The Coxeter system of `A₁ × A₁`. -/
abbrev csA1A1 : CoxeterSystem a1a1 a1a1.Group := a1a1.toCoxeterSystem

/-- The swap `0 ↔ 1` preserves the Coxeter matrix of `A₁ × A₁`. -/
theorem a1a1_swap (i i' : Fin 2) :
    a1a1 (Equiv.swap 0 1 i) (Equiv.swap 0 1 i') = a1a1 i i' := by
  fin_cases i <;> fin_cases i' <;> rfl

/-- The endomorphism of `W̃` swapping `s₀` and `s₁`. -/
def swapHom : a1a1.Group →* a1a1.Group :=
  csA1A1.lift ⟨fun i ↦ csA1A1.simple (Equiv.swap 0 1 i), fun i i' ↦ by
    rw [← a1a1_swap]; exact csA1A1.simple_mul_simple_pow _ _⟩

/-- `swapHom(s_i) = s_{σ(i)}`. -/
theorem swapHom_simple (i : Fin 2) : swapHom (csA1A1.simple i) = csA1A1.simple (Equiv.swap 0 1 i) :=
  csA1A1.lift_apply_simple _ i

/-- `swapHom` is an involution. -/
theorem swapHom_comp : swapHom.comp swapHom = MonoidHom.id _ :=
  csA1A1.ext_simple fun i ↦ by
    rw [MonoidHom.comp_apply, swapHom_simple, swapHom_simple, Equiv.swap_apply_self,
      MonoidHom.id_apply]

/-- The diagram automorphism `ι` of `A₁ × A₁` swapping `s₀` and `s₁`. -/
def swapAut : MulAut a1a1.Group := swapHom.toMulEquiv swapHom swapHom_comp swapHom_comp

/-- `ι(s_i) = s_{σ(i)}`. -/
theorem swapAut_simple (i : Fin 2) : swapAut (csA1A1.simple i) = csA1A1.simple (Equiv.swap 0 1 i) :=
  swapHom_simple i

/-- The swap is a diagram automorphism of `A₁ × A₁` (it permutes `S̃` without fixing it). -/
theorem isDiagramAutomorphism_swapAut : csA1A1.IsDiagramAutomorphism swapAut := by
  refine ⟨?_, 2, two_pos, ?_⟩
  · ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨Equiv.swap 0 1 i, (swapAut_simple i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨Equiv.swap 0 1 i, rfl⟩, by rw [swapAut_simple, Equiv.swap_apply_self]⟩
  · ext x
    exact DFunLike.congr_fun swapHom_comp x

/-- A homomorphism separating `s₀` and `s₁`. -/
def detector : a1a1.Group →* Multiplicative (ZMod 2 × ZMod 2) :=
  csA1A1.lift ⟨fun i ↦ Multiplicative.ofAdd (if i = 0 then ((1, 0) : ZMod 2 × ZMod 2) else (0, 1)),
    fun i i' ↦ by fin_cases i <;> fin_cases i' <;> decide⟩

/-- `s₀ ≠ s₁` in `A₁ × A₁`. -/
theorem simple_zero_ne_one : csA1A1.simple 0 ≠ csA1A1.simple 1 := by
  intro h
  have := congrArg detector h
  simp only [detector] at this
  exact absurd this (by decide)

/-- `s₀` and `s₁` commute in `A₁ × A₁`. -/
theorem simple_zero_mul_one_comm :
    csA1A1.simple 1 * csA1A1.simple 0 = csA1A1.simple 0 * csA1A1.simple 1 := by
  have h := csA1A1.simple_mul_simple_pow 0 1
  have h2 : a1a1 0 1 = 2 := rfl
  rw [h2, pow_two, mul_eq_one_iff_eq_inv, mul_inv_rev, inv_simple, inv_simple] at h
  exact h.symm

/-- `w₀ = s₀ s₁` is fixed by the swap. -/
theorem swap_fixed : csA1A1.simple 0 * csA1A1.simple 1 ∈ fixedSubgroup swapAut := by
  change swapAut (csA1A1.simple 0 * csA1A1.simple 1) = csA1A1.simple 0 * csA1A1.simple 1
  rw [map_mul, swapAut_simple, swapAut_simple]
  exact simple_zero_mul_one_comm

/-- Test (§16.2): the generator `w₀ = s₀s₁` of `W = W̃^ι` has weight `L(w₀) = 2`, although it
is a simple reflection of `W` (unequal parameters). -/
theorem quasisplitWeight_swap :
    csA1A1.quasisplitWeight swapAut ⟨_, swap_fixed⟩ = 2 := by
  simp only [quasisplitWeight]
  have hle := csA1A1.length_mul_le (csA1A1.simple 0) (csA1A1.simple 1)
  have hpar := csA1A1.length_mul_mod_two (csA1A1.simple 0) (csA1A1.simple 1)
  have hne : csA1A1.length (csA1A1.simple 0 * csA1A1.simple 1) ≠ 0 := by
    rw [Ne, length_eq_zero_iff, mul_eq_one_iff_eq_inv, inv_simple]
    exact simple_zero_ne_one
  simp only [length_simple] at hle hpar
  omega

/-- Non-instance: `s₀ ∉ W^ι` for `J = ∅` (the swap moves `s₀`), so `W^u ≠ 𝐖`. -/
theorem simple_zero_notMem_relativeFixedWeylGroup :
    csA1A1.simple 0 ∉ csA1A1.relativeFixedWeylGroup swapAut ∅ := by
  rintro ⟨-, h⟩
  change swapAut (csA1A1.simple 0) = csA1A1.simple 0 at h
  rw [swapAut_simple] at h
  exact simple_zero_ne_one h.symm

/-- The swap has one orbit `{0, 1}` on `S̃ − ∅`. -/
theorem swap_orbit :
    ∃ k ∈ csA1A1.relativeSimpleOrbits swapAut ∅, (0 : Fin 2) ∈ k ∧ (1 : Fin 2) ∈ k :=
  ⟨_, ⟨0, Set.notMem_empty 0, rfl⟩,
    ⟨0, by simp only [zpow_ofNat, pow_zero, Fin.isValue, CoxeterMatrix.toCoxeterSystem_simple,
      MulAut.one_apply]⟩,
    ⟨1, by rw [zpow_one, swapAut_simple, Equiv.swap_apply_left]⟩⟩

/-- `(s₀s₁)² = 1` in `A₁ × A₁`. -/
theorem simple_zero_mul_one_mul_self :
    csA1A1.simple 0 * csA1A1.simple 1 * (csA1A1.simple 0 * csA1A1.simple 1) = 1 := by
  have h := csA1A1.simple_mul_simple_pow 0 1
  have h2 : a1a1 0 1 = 2 := rfl
  rwa [h2, pow_two] at h

/-- Every element of `A₁ × A₁` is `1`, `s₀`, `s₁` or `s₀s₁`. -/
theorem a1a1_cases (w : a1a1.Group) :
    w = 1 ∨ w = csA1A1.simple 0 ∨ w = csA1A1.simple 1 ∨
      w = csA1A1.simple 0 * csA1A1.simple 1 := by
  refine csA1A1.simple_induction_left (p := fun w ↦ w = 1 ∨ w = csA1A1.simple 0 ∨
    w = csA1A1.simple 1 ∨ w = csA1A1.simple 0 * csA1A1.simple 1) w (Or.inl rfl)
    fun w i hw ↦ ?_
  fin_cases i <;> rcases hw with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl (mul_one _))
  · exact Or.inl (csA1A1.simple_mul_simple_self 0)
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inr (Or.inl (csA1A1.simple_mul_simple_cancel_left 0)))
  · exact Or.inr (Or.inr (Or.inl (mul_one _)))
  · exact Or.inr (Or.inr (Or.inr simple_zero_mul_one_comm))
  · exact Or.inl (csA1A1.simple_mul_simple_self 1)
  · refine Or.inr (Or.inl ?_)
    show csA1A1.simple 1 * (csA1A1.simple 0 * csA1A1.simple 1) = csA1A1.simple 0
    rw [← mul_assoc, simple_zero_mul_one_comm, mul_assoc, csA1A1.simple_mul_simple_self, mul_one]

/-- `s₁ (s₀ x) = s₀ (s₁ x)` in `A₁ × A₁`. -/
theorem simple_one_mul_zero_mul (x : a1a1.Group) :
    csA1A1.simple 1 * (csA1A1.simple 0 * x) = csA1A1.simple 0 * (csA1A1.simple 1 * x) := by
  rw [← mul_assoc, simple_zero_mul_one_comm, mul_assoc]

/-- `ℓ(s₀s₁) = 2` (the length computation of `quasisplitWeight_swap`). -/
theorem length_simple_zero_mul_one :
    csA1A1.length (csA1A1.simple 0 * csA1A1.simple 1) = 2 :=
  quasisplitWeight_swap

/-- The endomorphism of `W̃ = A₁ × A₁` with `s₀ ↦ s₀s₁`, `s₁ ↦ s₁`. -/
def shearHom : a1a1.Group →* a1a1.Group :=
  csA1A1.lift ⟨fun i ↦ if i = 0 then csA1A1.simple 0 * csA1A1.simple 1 else csA1A1.simple 1,
    fun i i' ↦ by
      have h2 : a1a1 0 1 = 2 := rfl
      have h2' : a1a1 1 0 = 2 := rfl
      fin_cases i <;> fin_cases i' <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero,
          CoxeterMatrix.diagonal, h2, h2', pow_one, pow_two, mul_assoc, simple_one_mul_zero_mul,
          csA1A1.simple_mul_simple_self, mul_one]⟩

theorem shearHom_simple_zero :
    shearHom (csA1A1.simple 0) = csA1A1.simple 0 * csA1A1.simple 1 :=
  csA1A1.lift_apply_simple _ 0

theorem shearHom_simple_one : shearHom (csA1A1.simple 1) = csA1A1.simple 1 :=
  csA1A1.lift_apply_simple _ 1

/-- `shearHom` is an involution. -/
theorem shearHom_comp : shearHom.comp shearHom = MonoidHom.id _ :=
  csA1A1.ext_simple fun i ↦ by
    fin_cases i
    · rw [MonoidHom.comp_apply, Fin.zero_eta, shearHom_simple_zero, map_mul, shearHom_simple_zero,
        shearHom_simple_one, mul_assoc, csA1A1.simple_mul_simple_self, mul_one,
        MonoidHom.id_apply]
    · rw [MonoidHom.comp_apply, Fin.mk_one, shearHom_simple_one, shearHom_simple_one,
        MonoidHom.id_apply]

/-- The automorphism of `A₁ × A₁` with `s₀ ↦ s₀s₁`, `s₁ ↦ s₁`. -/
def shearAut : MulAut a1a1.Group := shearHom.toMulEquiv shearHom shearHom_comp shearHom_comp

/-- Non-instance: the automorphism `s₀ ↦ s₀s₁`, `s₁ ↦ s₁` of `A₁ × A₁` (of order `2`) is not a
diagram automorphism: it does not preserve `S̃`, as `ℓ(s₀s₁) = 2`. -/
theorem not_isDiagramAutomorphism_shearAut : ¬ csA1A1.IsDiagramAutomorphism shearAut := by
  rintro ⟨h, -⟩
  obtain ⟨j, hj⟩ : shearAut (csA1A1.simple 0) ∈ Set.range csA1A1.simple :=
    h ▸ ⟨_, ⟨0, rfl⟩, rfl⟩
  have hl := congrArg csA1A1.length hj
  change csA1A1.length _ = csA1A1.length (shearHom (csA1A1.simple 0)) at hl
  rw [length_simple, shearHom_simple_zero, length_simple_zero_mul_one] at hl
  omega

/-- The Coxeter system of type `A₁`. -/
abbrev csA1 : CoxeterSystem (CoxeterMatrix.A 1) (CoxeterMatrix.A 1).Group :=
  (CoxeterMatrix.A 1).toCoxeterSystem

/-- Every element of `A₁` is `1` or `s₀`. -/
theorem a1_cases (w : (CoxeterMatrix.A 1).Group) : w = 1 ∨ w = csA1.simple 0 := by
  refine csA1.simple_induction_left (p := fun w ↦ w = 1 ∨ w = csA1.simple 0) w (Or.inl rfl)
    fun w i hw ↦ ?_
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rcases hw with rfl | rfl
  · exact Or.inr (mul_one _)
  · exact Or.inl (csA1.simple_mul_simple_self 0)

/-- The homomorphism `A₁ → W̃^ι`, `s₀ ↦ w₀ = s₀s₁`. -/
def a1ToFixed : (CoxeterMatrix.A 1).Group →* fixedSubgroup swapAut :=
  csA1.lift ⟨fun _ ↦ ⟨_, swap_fixed⟩, fun i i' ↦ by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : i' = 0 := Subsingleton.elim _ _
    rw [CoxeterMatrix.diagonal, pow_one]
    exact Subtype.ext simple_zero_mul_one_mul_self⟩

theorem a1ToFixed_simple (i : Fin 1) : a1ToFixed (csA1.simple i) = ⟨_, swap_fixed⟩ :=
  csA1.lift_apply_simple _ i

theorem a1ToFixed_bijective : Function.Bijective a1ToFixed := by
  refine ⟨(injective_iff_map_eq_one _).2 fun a ha ↦ ?_, fun y ↦ ?_⟩
  · rcases a1_cases a with rfl | rfl
    · rfl
    · rw [a1ToFixed_simple] at ha
      have h := congrArg (fun x : fixedSubgroup swapAut ↦ csA1A1.length x) ha
      simp only [OneMemClass.coe_one, length_one, length_simple_zero_mul_one] at h
      omega
  · obtain ⟨y, hy⟩ := y
    have hy' : swapAut y = y := hy
    rcases a1a1_cases y with rfl | rfl | rfl | rfl
    · exact ⟨1, by rw [map_one]; rfl⟩
    · rw [swapAut_simple, Equiv.swap_apply_left] at hy'
      exact absurd hy' simple_zero_ne_one.symm
    · rw [swapAut_simple, Equiv.swap_apply_right] at hy'
      exact absurd hy' simple_zero_ne_one
    · exact ⟨csA1.simple 0, a1ToFixed_simple 0⟩

/-- Every `ι`-orbit on `S̃ = {s₀, s₁}` is `{0, 1}`. -/
theorem swap_orbit_eq_univ (i : Fin 2) :
    {j | ∃ n : ℤ, (swapAut ^ n) (csA1A1.simple i) = csA1A1.simple j} = Set.univ := by
  refine Set.eq_univ_of_forall fun j ↦ ?_
  by_cases h : j = i
  · exact ⟨0, by rw [h, zpow_zero, MulAut.one_apply]⟩
  · refine ⟨1, ?_⟩
    rw [zpow_one, swapAut_simple]
    congr 1
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl

/-- `A₁ × A₁` is finite. -/
theorem finite_parabolicSubgroup_univ : Finite (csA1A1.parabolicSubgroup Set.univ) := by
  have h : (Set.univ : Set a1a1.Group) ⊆ {1, csA1A1.simple 0, csA1A1.simple 1,
      csA1A1.simple 0 * csA1A1.simple 1} := fun w _ ↦ a1a1_cases w
  have : Finite a1a1.Group := Set.finite_univ_iff.mp ((Set.toFinite _).subset h)
  infer_instance

/-- The longest element of `A₁ × A₁` is `w₀ = s₀s₁`. -/
theorem parabolicLongestElement_univ (hI : Finite (csA1A1.parabolicSubgroup Set.univ)) :
    csA1A1.parabolicLongestElement Set.univ hI = csA1A1.simple 0 * csA1A1.simple 1 := by
  obtain ⟨-, hmax⟩ : _ ∧ ∀ v ∈ (csA1A1.parabolicSubgroup Set.univ : Set a1a1.Group),
      csA1A1.length v ≤ csA1A1.length (csA1A1.parabolicLongestElement Set.univ hI) :=
    (Set.exists_max_image _ csA1A1.length (Set.toFinite _)
      ⟨1, (csA1A1.parabolicSubgroup Set.univ).one_mem⟩).choose_spec
  have h2 := hmax (csA1A1.simple 0 * csA1A1.simple 1) (by
    rw [parabolicSubgroup, Set.image_univ, csA1A1.subgroup_closure_range_simple]
    exact Subgroup.mem_top _)
  rw [length_simple_zero_mul_one] at h2
  rcases a1a1_cases (csA1A1.parabolicLongestElement Set.univ hI) with h' | h' | h' | h'
  · rw [h', length_one] at h2
    omega
  · rw [h', length_simple] at h2
    omega
  · rw [h', length_simple] at h2
    omega
  · exact h'

/-- Test (§16.2): `A₁` with the weight `L = 2ℓ` is in the quasisplit case, via
`W̃ = A₁ × A₁`, `ι` the swap and `w₀ = s₀s₁ ↦ s`. -/
theorem nonempty_quasisplitData_a1 :
    Nonempty (csA1.QuasisplitData (fun w ↦ 2 * csA1.length w)) := by
  let e := MulEquiv.ofBijective a1ToFixed a1ToFixed_bijective
  have he : ∀ i, (e (csA1.simple i) : a1a1.Group) = csA1A1.simple 0 * csA1A1.simple 1 :=
    fun i ↦ congrArg Subtype.val (a1ToFixed_simple i)
  refine ⟨{
    Btilde := Fin 2
    Wtilde := a1a1.Group
    Mtilde := a1a1
    cstilde := csA1A1
    finite := inferInstance
    ι := swapAut
    isDiagramAutomorphism := isDiagramAutomorphism_swapAut
    equiv := e
    range_simple := ?_
    weight := ?_ }⟩
  · ext w
    simp only [Set.mem_range, he, exists_const, Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      exact ⟨Set.univ, ⟨⟨0, (swap_orbit_eq_univ 0).symm⟩, finite_parabolicSubgroup_univ⟩,
        (parabolicLongestElement_univ _).symm⟩
    · rintro ⟨I, ⟨⟨i, hi⟩, hfin⟩, rfl⟩
      rw [swap_orbit_eq_univ] at hi
      subst hi
      exact (parabolicLongestElement_univ _).symm
  · intro w
    rcases a1_cases w with rfl | rfl
    · simp only [length_one, mul_zero, map_one, quasisplitWeight, OneMemClass.coe_one]
    · rw [length_simple, quasisplitWeight, he, length_simple_zero_mul_one]

end CoxeterSystem

namespace Module.Basis

variable {W H : Type*} [Group W] [Ring H] [Algebra ℤ[T;T⁻¹] H] (c : Module.Basis W ℤ[T;T⁻¹] H)

/-- For `c₀ = {y}`, `a′(x) = a(yx)` (left multiplication by `y`). -/
theorem lusztigAPrime_singleton (y x : W) : c.lusztigAPrime {y} x = c.lusztigA (y * x) := by
  rw [lusztigAPrime, dif_pos (Set.singleton_nonempty y)]
  have := (Set.singleton_nonempty y).some_mem
  rw [Set.mem_singleton_iff] at this
  rw [this]

/-- For `c₀ = {1}`, `a′ = a`. -/
theorem lusztigAPrime_one : c.lusztigAPrime {1} = c.lusztigA :=
  funext fun x ↦ by rw [lusztigAPrime_singleton, one_mul]

/-- For `c₀ = ∅`, `a′ = 0` (the decided degenerate value). -/
theorem lusztigAPrime_empty (x : W) : c.lusztigAPrime ∅ x = 0 := by
  simp [lusztigAPrime]

end Module.Basis

namespace ComplementaryLemmas.Excellent

open CoxeterSystem ComplementaryLemmas.Coxeter Published3.Coxeter LongestElementSanity

section General

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  {u : MulAut W} {J k : Set B}

/-- `J` is `u`-excellent if and only if `u` lies in the library's group of diagram automorphisms,
`J` is `u`-stable and finitary, and `w₀^{J∪k}` conjugates `J` to itself for every `k` in the
library's index set `K`. -/
theorem isExcellent_iff : cs.IsExcellent u J ↔ u ∈ cs.diagramAutGroup ∧
    u '' (cs.simple '' J) = cs.simple '' J ∧ cs.IsFinitary J ∧
    ∀ k ∈ cs.extendingOrbits u J, ∀ hk : Finite (cs.parabolicSubgroup (J ∪ k)),
      MulAut.conj (cs.parabolicLongestElement (J ∪ k) hk) '' (cs.simple '' J) = cs.simple '' J := by
  have key (hu : u '' Set.range cs.simple = Set.range cs.simple)
      (hJ : u '' (cs.simple '' J) = cs.simple '' J) : cs.extendingOrbits u J =
        {k | k ∈ cs.relativeSimpleOrbits u J ∧ Finite (cs.parabolicSubgroup (J ∪ k))} := by
    refine LongestElementSanity.extendingOrbits_eq_of_stable cs u J (fun i => ?_)
      fun i j hij => ⟨fun hi => ?_, fun hj => ?_⟩
    · obtain ⟨j, hj⟩ := hu.subset ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨j, hj.symm⟩
    · obtain ⟨l, hl, he⟩ := hJ.subset ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      rwa [simple_injective cs (hij.symm.trans he.symm)]
    · obtain ⟨_, ⟨l, hl, rfl⟩, he⟩ := hJ.superset ⟨j, hj, rfl⟩
      rwa [simple_injective cs (u.injective (hij.trans he.symm))]
  constructor
  · intro h
    refine ⟨h.image_range_simple, h.image_simple, h.finite, fun k hk => ?_⟩
    rw [key h.image_range_simple h.image_simple] at hk
    exact h.conj_longest k hk.1
  · rintro ⟨hu, hJ, hfin, h⟩
    refine ⟨hu, hJ, hfin, fun k hk hf => h k ?_ hf⟩
    rw [key hu hJ]
    exact ⟨hk, hf⟩

/-- An orbit of `u` on the simple reflections is `u`-stable. -/
theorem image_simple_of_mem_relativeSimpleOrbits
    (hu : u '' Set.range cs.simple = Set.range cs.simple)
    (hk : k ∈ cs.relativeSimpleOrbits u J) : u '' (cs.simple '' k) = cs.simple '' k := by
  obtain ⟨i, -, rfl⟩ := hk
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨j, ⟨n, hn⟩, rfl⟩, rfl⟩
    obtain ⟨l, hl⟩ := hu.subset ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨l, ⟨1 + n, by rw [zpow_one_add, MulAut.mul_apply, hn, hl]⟩, hl⟩
  · rintro _ ⟨j, ⟨n, hn⟩, rfl⟩
    obtain ⟨_, ⟨l, rfl⟩, hl⟩ := hu.superset ⟨j, rfl⟩
    refine ⟨_, ⟨l, ⟨-1 + n, ?_⟩, rfl⟩, hl⟩
    rw [zpow_add, MulAut.mul_apply, hn, ← hl, zpow_neg_one, MulAut.inv_apply_self]

/-- If `J` is `u`-excellent, then `τ_k = w₀^{J∪k} w₀^J` has order `2` for every `k ∈ K`. -/
theorem orderOf_relativeLongestElement (h : cs.IsExcellent u J)
    (hk : k ∈ cs.relativeSimpleOrbits u J) (hJk : Finite (cs.parabolicSubgroup (J ∪ k))) :
    orderOf (cs.relativeLongestElement J k hJk h.finite) = 2 := by
  have hJ := h.finite
  have h1 := map_parabolicLongestElement cs hJ (h.conj_longest k hk hJk)
  have h2 := parabolicLongestElement_mul_self cs hJk
  have h3 := parabolicLongestElement_mul_self cs hJ
  rw [MulAut.conj_apply, inv_eq_of_mul_eq_one_left h2] at h1
  refine orderOf_eq_prime (by rw [pow_two, relativeLongestElement, ← mul_assoc, h1, h3]) ?_
  obtain ⟨i, hi, rfl⟩ := hk
  intro h4
  rw [relativeLongestElement, mul_eq_one_iff_eq_inv, inv_eq_of_mul_eq_one_left h3] at h4
  refine hi (mem_of_isLeftDescent cs (parabolicLongestElement_mem cs hJ) ?_)
  rw [← h4]
  exact isLeftDescent_parabolicLongestElement cs hJk (Or.inr ⟨0, by simp⟩)

/-- If `J` is `u`-excellent, then `τ_k` lies in `W^u` for every `k ∈ K`. -/
theorem relativeLongestElement_mem (h : cs.IsExcellent u J)
    (hk : k ∈ cs.relativeSimpleOrbits u J) (hJk : Finite (cs.parabolicSubgroup (J ∪ k))) :
    cs.relativeLongestElement J k hJk h.finite ∈ cs.relativeFixedWeylGroup u J := by
  have hJ := h.finite
  refine ⟨⟨mul_mem ?_ (Subgroup.le_normalizer (parabolicLongestElement_mem cs hJ)), ?_⟩, ?_⟩
  · exact h.mem_normalizer cs hk hJk
  · intro x hx
    have key {y : W} (hy : y ∈ cs.parabolicSubgroup J) := length_mul_add_length cs hJk
      (Subgroup.closure_mono (Set.image_mono Set.subset_union_left) hy)
    have h1 := key (parabolicLongestElement_mem cs hJ)
    have h2 := key (mul_mem (parabolicLongestElement_mem cs hJ) hx)
    have h3 := length_le_parabolicLongestElement cs hJ
      (mul_mem (parabolicLongestElement_mem cs hJ) hx)
    rw [relativeLongestElement, mul_assoc]
    omega
  · have h1 : u '' (cs.simple '' (J ∪ k)) = cs.simple '' (J ∪ k) := by
      rw [Set.image_union, Set.image_union, h.image_simple,
        image_simple_of_mem_relativeSimpleOrbits cs h.image_range_simple hk]
    change u (_ * _) = _ * _
    rw [map_mul, map_parabolicLongestElement cs hJ h.image_simple,
      map_parabolicLongestElement cs hJk h1]

end General

/-- The Coxeter system of type `B₂`. -/
abbrev b2 := dcs 4 (by decide)

/-- The character `s₀ ↦ 1`, `s₁ ↦ -1` of the Weyl group of type `B₂`. -/
def b2Character : (dihedralMatrix 4 (by decide)).Group →* ℤˣ :=
  b2.lift ⟨![1, -1], fun i j => by fin_cases i <;> fin_cases j <;> decide⟩

theorem b2Character_simple (i : Fin 2) : b2Character (b2.simple i) = ![1, -1] i :=
  lift_apply_simple _ _ i

/-- Example: in type `B₂` the set `J = {s₀}` is excellent for `u = 1`: `w₀` conjugates `s₀` to a
simple reflection, and `s₁` is not conjugate to `s₀`. -/
theorem isExcellent_singleton_b2 : b2.IsExcellent 1 {0} where
  image_range_simple := Set.image_id _
  image_simple := Set.image_id _
  finite := finite_parabolicSubgroup_singleton _ 0
  conj_longest k _ hk := by
    have h1 := length_conj_parabolicLongestElement b2 hk
      (simple_mem_parabolicSubgroup b2 (Or.inl rfl : (0 : Fin 2) ∈ {0} ∪ k))
    rw [length_simple, length_eq_one_iff] at h1
    obtain ⟨i, hi⟩ := h1
    have h2 := congrArg b2Character hi
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, b2Character_simple,
      b2Character_simple] at h2
    obtain rfl : i = 0 := by revert h2; fin_cases i <;> decide
    rw [Set.image_singleton, Set.image_singleton, MulAut.conj_apply, hi]

/-- Non-example: in type `A₂` the set `J = {s₀}` is not excellent for `u = 1`, as `w₀` conjugates
`s₀` to `s₁`. -/
theorem not_isExcellent_singleton_a2 : ¬ a2.IsExcellent 1 {0} := by
  intro h
  have hu : ({0} ∪ {1} : Set (Fin 2)) = Set.univ := by
    ext i
    fin_cases i <;> simp
  have hk : Finite (a2.parabolicSubgroup ({0} ∪ {1})) := hu ▸ a2_finite_univ
  have h1 := h.conj_longest {1} ⟨1, by decide, (orbit_one 3 (by decide) (by decide) 1).symm⟩ hk
  have h2 : a2.parabolicLongestElement ({0} ∪ {1}) hk =
      a2.simple 0 * a2.simple 1 * a2.simple 0 := by
    rw [← parabolicLongestElement_univ_a2]
    congr 1
  rw [h2, Set.image_singleton, Set.image_singleton, Set.singleton_eq_singleton_iff,
    MulAut.conj_apply] at h1
  have h3 := congrArg (realise 3 (by decide)) h1
  simp only [map_mul, map_inv, realise_simple] at h3
  revert h3
  decide

/-- Non-example: `J = S` is not excellent in the infinite dihedral group, as `W_J` is infinite. -/
theorem not_isExcellent_univ_infiniteDihedral :
    ¬ CoxeterMatrix.infiniteDihedral.toCoxeterSystem.IsExcellent 1 Set.univ :=
  fun h => not_isFinitary_univ_affineA1 h.finite

/-- Non-example: the swap of `A₁ × A₁` moves `s₀`, so that `J = {s₀}` is not stable and not
excellent, although `w₀` conjugates `J` to itself. -/
theorem not_isExcellent_swap_singleton : ¬ csA1A1.IsExcellent CoxeterSystem.swapAut {0} := by
  intro h
  have h1 := h.image_simple
  rw [Set.image_singleton, Set.image_singleton, Set.singleton_eq_singleton_iff,
    CoxeterSystem.swapAut_simple] at h1
  exact simple_zero_ne_one h1.symm

end ComplementaryLemmas.Excellent
