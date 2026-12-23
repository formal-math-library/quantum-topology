/-
Tests for strong flattenings.
-/
import Canon.RingTheory.KTheory.StrongFlattening
import Canon.RingTheory.KTheory.FlattenedBloch.Sanity
import Canon.Lemmas.ExtendedBloch.Decorated.GluingFlattening
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.RefinedValue
import Canon.Lemmas.FiniteTypeFoundations.BlochWignerHom
import Canon.Lemmas.FiniteTypeFoundations.WhiteheadTriangulation.Flattening
import Canon.Topology.Triangulation.NormalPath.Sanity

/-!
# Tests for strong flattenings

The edges carry their log-parameters as the cross-ratio convention asks: a lifted five-term
configuration has vanishing signed sums at all ten edges. The double of a tetrahedron with one
flattening on both copies is strongly flattened and has class zero; changing an integer on one
copy destroys this. So do different log-parameters at two corners which a link curve joins. The
regular shapes flatten the figure-eight gluing strongly, and neither the link curves, nor the
parity, nor the orientation can be left out; the sums round the edges are among those along the
link curves. For a cycle labelled by `PSL(2, ℂ)` and a point at infinity the cross ratios of the
labelled points have strong flattenings, and the class of each of them lies in the extended Bloch
group.
-/

namespace StrongFlatteningSanity

open FlattenedBloch OrderedGluingSanity

/-- The values at the six edges, the same in both directions. -/
theorem edgeParam_values (F : Flattening) :
    F.edgeParam 0 1 = F.logParam 0 ∧ F.edgeParam 2 3 = F.logParam 0 ∧
    F.edgeParam 0 3 = F.logParam 1 ∧ F.edgeParam 1 2 = F.logParam 1 ∧
    F.edgeParam 0 2 = F.logParam 2 ∧ F.edgeParam 1 3 = F.logParam 2 ∧
    (∀ a b, F.edgeParam a b = F.edgeParam b a ∧ F.edgeParity a b = F.edgeParity b a) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun a b => ?_⟩
  fin_cases a <;> fin_cases b <;> exact ⟨rfl, rfl⟩

/-- Opposite edges have the same parameters, and the parity of the edge `02` differs from that
of the sum of the other two. -/
theorem edgeParity_values (F : Flattening) :
    F.edgeParity 0 1 = F.p ∧ F.edgeParity 1 2 = F.q ∧ F.edgeParity 1 3 = F.p + F.q + 1 ∧
      ∀ a i j : Fin 4, a ≠ i → a ≠ j → i ≠ j →
        F.edgeParam a (OrderedGluing.fourth a i j) = F.edgeParam i j := by
  refine ⟨rfl, rfl, rfl, fun a i j hai haj hij => congrArg F.logParam ?_⟩
  revert a i j
  decide

/-- The logarithms at the edge from `a` are logarithms of the cross-ratio there, up to sign. -/
theorem exp_edgeParam (F : Flattening) :
    Complex.exp (F.edgeParam 0 3) = (-1 : ℂ) ^ (F.edgeParity 0 3).val * (1 - F.z.1)⁻¹ :=
  FlattenedBlochSanity.exp_logParam F 1

/-- A lifted five-term configuration, as the five faces of a simplex with five vertices, has
signed sum zero at each of the ten edges. -/
theorem edgeSum_fiveTerm (F : Fin 5 → Flattening) (hF : IsLiftedFiveTerm F) (a b : Fin 5)
    (hab : a < b) :
    ∑ i : Fin 5, ∑ c : Fin 4, ∑ d : Fin 4,
      (if i.succAbove c = a ∧ i.succAbove d = b then
        (-1 : ℤ) ^ (i : ℕ) • (F i).edgeParam c d else 0) = 0 := by
  obtain ⟨-, h₂, h₃, k₃, h₄, k₄⟩ := hF
  have s : ∀ i, (F i).logParam 2 = -(F i).logParam 0 - (F i).logParam 1 := fun i => by
    linear_combination FlattenedBlochSanity.logParam_sum (F i)
  fin_cases a <;> fin_cases b <;> simp at hab <;>
    simp only [Fin.sum_univ_five, Fin.sum_univ_four] <;>
    simp +decide only [↓reduceIte, zero_add, add_zero, Fin.isValue] <;>
    simp [Flattening.edgeParam, edgePair, s, h₂, h₃, k₃, h₄, k₄] <;> ring

/-- The log-parameters as combinations of the first two. -/
def pairVector : Fin 3 → ℤ × ℤ :=
  ![(1, 0), (0, 1), (-1, -1)]

/-- The combination at the corner `a` crossed from the side `i` to the side `j`. -/
def cornerVector (a i j : Fin 4) : ℤ × ℤ :=
  OrderedGluing.cornerSign 1 a i j • pairVector (edgePair a (OrderedGluing.fourth a i j))

/-- A potential on the sides at a vertex whose differences are the corner combinations. -/
def sideVector (a i : Fin 4) : ℤ × ℤ :=
  -cornerVector a (if a = 0 then 1 else 0) i

/-- The value of a combination at a flattening. -/
noncomputable def evalVector (F : Flattening) (v : ℤ × ℤ) : ℂ :=
  v.1 * F.logParam 0 + v.2 * F.logParam 1

theorem potential_spec (F : Flattening) (a i j : Fin 4) (hai : a ≠ i) (haj : a ≠ j)
    (hij : i ≠ j) :
    (OrderedGluing.cornerSign 1 a i j : ℂ) * F.edgeParam a (OrderedGluing.fourth a i j) =
      evalVector F (sideVector a i) - evalVector F (sideVector a j) := by
  have key : ∀ a i j : Fin 4, a ≠ i → a ≠ j → i ≠ j →
      cornerVector a i j = sideVector a i - sideVector a j := by decide
  have hpair : ∀ k, evalVector F (pairVector k) = F.logParam k := fun k => by
    fin_cases k <;> simp [evalVector, pairVector]
    linear_combination -FlattenedBlochSanity.logParam_sum F
  have e : evalVector F (cornerVector a i j) =
      (OrderedGluing.cornerSign 1 a i j : ℂ) * F.edgeParam a (OrderedGluing.fourth a i j) := by
    rw [Flattening.edgeParam, ← hpair, cornerVector]
    simp [evalVector]
    ring
  rw [← e, key a i j hai haj hij]
  simp [evalVector]
  ring

/-- A parity potential on the sides. -/
def sideParity (F : Flattening) : Fin 4 → ZMod 2 :=
  ![F.p, 1, F.q, F.p + F.q + 1]

theorem sideParity_spec (F : Flattening) (i j : Fin 4) (hij : i ≠ j) :
    F.edgeParity i j = sideParity F i + sideParity F j + 1 := by
  have key : ∀ p q : ZMod 2, ∀ i j : Fin 4, i ≠ j →
      (![p, q, p + q + 1] : Fin 3 → ZMod 2) (edgePair i j) =
        (![p, 1, q, p + q + 1] : Fin 4 → ZMod 2) i + ![p, 1, q, p + q + 1] j + 1 := by decide
  exact key _ _ i j hij

/-- The first tetrahedron of the double. -/
def sheet₀ : Fin double.numTet := (0 : Fin 2)

/-- The second tetrahedron of the double. -/
def sheet₁ : Fin double.numTet := (1 : Fin 2)

/-- The signs `1, -1`. -/
def signs : Fin double.numTet → ℤ := (![1, -1] : Fin 2 → ℤ)

theorem sheet_spec : (∀ t, t = sheet₀ ∨ t = sheet₁) ∧ sheet₀ ≠ sheet₁ ∧ signs sheet₀ = 1 ∧
    signs sheet₁ = -1 ∧ (∀ i, double.partner (sheet₀, i) = (sheet₁, i)) ∧
    ∀ i, double.partner (sheet₁, i) = (sheet₀, i) :=
  ⟨(by decide : ∀ t : Fin 2, t = 0 ∨ t = 1), (by decide : (0 : Fin 2) ≠ 1), rfl, rfl,
    fun _ => rfl, fun _ => rfl⟩

open Classical in
/-- In the double an edge is identified exactly with itself and the same edge of the other
tetrahedron. -/
theorem edgeClass (t : Fin double.numTet) (a b : Fin 4) (hab : a < b) :
    (Finset.univ.filter fun e' : Fin double.numTet × Fin 4 × Fin 4 =>
        double.EdgeGlued (t, a, b) e') = {(sheet₀, a, b), (sheet₁, a, b)} := by
  have hinv : ∀ x y, double.EdgeGlued x y → x.2 = y.2 := by
    intro x y h
    induction h with
    | rel x y h =>
      obtain ⟨i, k, l, hk, hl, rfl⟩ := h
      exact Prod.ext hk hl
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  have h01 : double.EdgeGlued (sheet₀, a, b) (sheet₁, a, b) :=
    NormalPathSanity.edgeGlued_double a b hab.ne
  ext ⟨t', a', b'⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := Prod.ext_iff.1 (hinv _ _ h)
    rcases sheet_spec.1 t' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro h
    rcases sheet_spec.1 t with rfl | rfl <;> rcases h with h | h <;>
      simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h
    · exact Relation.EqvGen.refl _
    · exact h01
    · exact Relation.EqvGen.symm _ _ h01
    · exact Relation.EqvGen.refl _

/-- The double with one flattening on both tetrahedra and opposite signs is strongly flattened,
and its class is zero. -/
theorem isStrongFlattening_double (F : Flattening) :
    IsStrongFlattening double signs (fun _ => F) ∧ flatteningClass signs (fun _ => F) = 0 := by
  classical
  obtain ⟨hcases, hne, hs₀, hs₁, hp₀, hp₁⟩ := sheet_spec
  refine ⟨⟨NormalPathSanity.isOrientation_double.1, fun e he => ?_, fun m γ a h => ?_,
    fun m γ h hij => ?_⟩, ?_⟩
  · obtain ⟨t, a, b⟩ := e
    rw [edgeClass t a b he, Finset.sum_pair (fun h => hne (Prod.ext_iff.1 h).1)]
    simp [hs₀, hs₁]
  · have hε : ∀ t i j b,
        OrderedGluing.cornerSign (signs t) b i j •
          signs t • F.edgeParam b (OrderedGluing.fourth b i j) =
          (OrderedGluing.cornerSign 1 b i j : ℂ) * F.edgeParam b (OrderedGluing.fourth b i j) := by
      intro t i j b
      rcases hcases t with rfl | rfl <;> simp [hs₀, hs₁, OrderedGluing.cornerSign]
    simp only [hε]
    have hnext : ∀ k, (γ (k + 1)).2.1 = (γ k).2.2 ∧ a (k + 1) = a k := fun k => by
      have e : (γ (k + 1)).2.1 = (γ k).2.2 := by
        have := congrArg Prod.snd (h.1 k)
        simp only [finRotate_apply] at this
        rcases hcases (γ k).1 with e | e <;> rw [e] at this <;> simp [hp₀, hp₁] at this <;>
          exact this.symm
      obtain ⟨-, l, h₁, h₂⟩ := h.2 k
      exact ⟨e, by rw [h₂, h₁, e]⟩
    have hterm : ∀ k,
        (OrderedGluing.cornerSign 1 (a k) (γ k).2.1 (γ k).2.2 : ℂ) *
            F.edgeParam (a k) (OrderedGluing.fourth (a k) (γ k).2.1 (γ k).2.2) =
          evalVector F (sideVector (a k) (γ k).2.1) -
            evalVector F (sideVector (a k) (γ k).2.2) := fun k => by
      rcases eq_or_ne (γ k).2.1 (γ k).2.2 with e | e
      · rw [e, sub_self]
        simp [OrderedGluing.cornerSign]
      · exact potential_spec F _ _ _ (h.2 k).1
          (by obtain ⟨-, l, h₁, -⟩ := h.2 k; rw [h₁]; exact Fin.succAbove_ne _ _) e
    rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_sub_distrib, sub_eq_zero]
    refine (Equiv.sum_comp (Equiv.addRight (1 : Fin (m + 1)))
      fun k => evalVector F (sideVector (a k) (γ k).2.1)).symm.trans ?_
    exact Finset.sum_congr rfl fun k _ => by
      simp only [Equiv.coe_addRight, (hnext k).1, (hnext k).2]
  · let τ : Fin (m + 1) → ZMod 2 := fun k => if (γ k).1 = sheet₀ then 0 else 1
    have hnext : ∀ k, (γ (k + 1)).2.1 = (γ k).2.2 ∧ τ (k + 1) = 1 + τ k := fun k => by
      have := h k
      rw [finRotate_apply] at this
      rcases hcases (γ k).1 with e | e <;> rw [e] at this <;>
        simp [hp₀, hp₁, Prod.ext_iff] at this <;>
        exact ⟨this.2.symm, by simp [τ, e, ← this.1, hne.symm, CharTwo.add_self_eq_zero]⟩
    rw [Finset.sum_congr rfl fun k _ => sideParity_spec F _ _ (hij k), Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    have e₁ : ∑ k, sideParity F (γ k).2.2 = ∑ k, sideParity F (γ k).2.1 :=
      (Finset.sum_congr rfl fun k _ => by simp only [Equiv.coe_addRight, (hnext k).1]).trans
        (Equiv.sum_comp (Equiv.addRight (1 : Fin (m + 1))) fun k => sideParity F (γ k).2.1)
    have e₂ : ∑ k : Fin (m + 1), (1 : ZMod 2) = 0 := by
      have hs : ∑ k, τ (k + 1) = ∑ k, τ k := Equiv.sum_comp (Equiv.addRight (1 : Fin (m + 1))) τ
      simp only [fun k => (hnext k).2, Finset.sum_add_distrib] at hs
      exact add_eq_right.1 hs
    rw [e₁, e₂, add_zero, CharTwo.add_self_eq_zero]
  · have hu : (Finset.univ : Finset (Fin double.numTet)) = {sheet₀, sheet₁} := by decide
    rw [flatteningClass, hu, Finset.sum_pair hne]
    simp [hs₀, hs₁]

/-- An oriented gluing of some tetrahedra, each carrying the same flattening, can be strongly
flattened, whichever flattening that is. -/
theorem exists_isStrongFlattening :
    ∃ (K : OrderedGluing) (ε : Fin K.numTet → ℤ), 0 < K.numTet ∧ K.IsOrientation ε ∧
      ∀ F : Flattening, IsStrongFlattening K ε fun _ => F :=
  ⟨double, signs, two_pos, NormalPathSanity.isOrientation_double.1,
    fun F => (isStrongFlattening_double F).1⟩

/-- Two tetrahedra with first integers of different parity, glued in a ring round their edges
`01`, are not strongly flattened, whatever the signs. -/
theorem not_isStrongFlattening_of_parity (K : OrderedGluing) (ε : Fin K.numTet → ℤ)
    (F : Fin K.numTet → Flattening) (s t : Fin K.numTet) (h₃ : K.partner (s, 3) = (t, 3))
    (h₂ : K.partner (t, 2) = (s, 2)) (hp : Odd ((F s).p + (F t).p)) :
    ¬ IsStrongFlattening K ε F := by
  intro h
  have h' := h.2.2.2 1 _ (NormalPathSanity.isLinkCurve_pair K s t h₃ h₂).1.1
    (by simp [Fin.forall_fin_two])
  have e : (((F s).p + (F t).p : ℤ) : ZMod 2) = 0 := by
    simpa [Fin.sum_univ_two, Flattening.edgeParity, edgePair, Flattening.parity] using h'
  rw [(ZMod.intCast_eq_one_iff_odd).2 hp] at e
  exact one_ne_zero e

/-- A passage back through its entry triangle must be barred from the parity condition: a path of
the double that turns back between three passages round the vertex `3` of one tetrahedron passes
parities of sum one, whatever the flattening. -/
theorem exists_isNormalPath_parity_one (F : Flattening) :
    ∃ γ : Fin 6 → Fin double.numTet × Fin 4 × Fin 4, double.IsNormalPath γ ∧
      ∑ k with (γ k).2.1 ≠ (γ k).2.2, F.edgeParity (γ k).2.1 (γ k).2.2 = 1 := by
  refine ⟨![(sheet₀, 0, 1), (sheet₁, 1, 1), (sheet₀, 1, 2), (sheet₁, 2, 2), (sheet₀, 2, 0),
    (sheet₁, 0, 0)], fun k => by fin_cases k <;> rfl, ?_⟩
  obtain ⟨h₀, h₁, -⟩ := edgeParity_values F
  have h₂ : F.edgeParity 2 0 = F.p + F.q + 1 := rfl
  simp [Finset.sum_filter, Fin.sum_univ_succ, h₀, h₁, h₂]
  ring_nf
  simp [show (2 : ZMod 2) = 0 from rfl]

/-- Two tetrahedra glued in a ring round their edges `01` with different log-parameters there are
not strongly flattened: the link curve round the end `1` of that edge sees their difference. -/
theorem not_isStrongFlattening_of_corner (K : OrderedGluing) (ε : Fin K.numTet → ℤ)
    (F : Fin K.numTet → Flattening) (hε : ∀ t, ε t = 1 ∨ ε t = -1) (s t : Fin K.numTet)
    (h₃ : K.partner (s, 3) = (t, 3)) (h₂ : K.partner (t, 2) = (s, 2))
    (hw : (F s).logParam 0 ≠ (F t).logParam 0) : ¬ IsStrongFlattening K ε F := by
  intro h
  have h' := h.2.2.1 1 _ _ (NormalPathSanity.isLinkCurve_pair K s t h₃ h₂).1
  have hf : OrderedGluing.fourth 1 2 3 = 0 ∧ OrderedGluing.fourth 1 3 2 = 0 := by decide
  have hc : OrderedGluing.cornerSign 1 1 2 3 = -1 ∧ OrderedGluing.cornerSign 1 1 3 2 = 1 := by
    decide
  have hmul : ∀ e a i j,
      OrderedGluing.cornerSign e a i j = e * OrderedGluing.cornerSign 1 a i j := fun e a i j => by
    simp [OrderedGluing.cornerSign]
  rw [Fin.sum_univ_two] at h'
  change OrderedGluing.cornerSign (ε s) 1 2 3 •
      ε s • (F s).edgeParam 1 (OrderedGluing.fourth 1 2 3) +
    OrderedGluing.cornerSign (ε t) 1 3 2 •
      ε t • (F t).edgeParam 1 (OrderedGluing.fourth 1 3 2) = 0 at h'
  rw [hmul (ε s), hmul (ε t), hc.1, hc.2, hf.1, hf.2] at h'
  have he : ∀ G : Flattening, G.edgeParam 1 0 = G.logParam 0 := fun _ => rfl
  apply hw
  rcases hε s with e₁ | e₁ <;> rcases hε t with e₂ | e₂ <;> simp [e₁, e₂, he] at h' <;>
    linear_combination -h'

/-- Changing the first integer on one of the two tetrahedra destroys the strong flattening: the
sum round the edge `01` is then `π i`. -/
theorem not_isStrongFlattening_double (F : Flattening) :
    ¬ IsStrongFlattening double signs
      (fun t => if t = sheet₀ then ⟨F.z, F.p + 1, F.q⟩ else F) := by
  classical
  intro h
  have h' := h.2.1 (sheet₀, 0, 1) (by decide : (0 : Fin 4) < 1)
  rw [edgeClass sheet₀ 0 1 (by decide),
    Finset.sum_pair (fun h => sheet_spec.2.1 (Prod.ext_iff.1 h).1)] at h'
  simp [sheet_spec.2.1.symm, sheet_spec.2.2.1, sheet_spec.2.2.2.1, Flattening.edgeParam, edgePair,
    Flattening.logParam, add_mul] at h'
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero
    (by linear_combination h')

/-- A tetrahedron whose triangles `2` and `3` are glued to each other, so that it closes round its
edge `01`, is not strongly flattened when the parity there is odd. -/
theorem not_isStrongFlattening_of_odd_ring (K : OrderedGluing) (ε : Fin K.numTet → ℤ)
    (F : Fin K.numTet → Flattening) (t : Fin K.numTet) (h : K.partner (t, 2) = (t, 3))
    (hp : Odd (F t).p) : ¬ IsStrongFlattening K ε F := by
  intro hF
  have h' := hF.2.2.2 0 (fun _ => (t, 3, 2)) (fun _ => h) fun _ => show (3 : Fin 4) ≠ 2 by decide
  have e : (((F t).p : ℤ) : ZMod 2) = 0 := by
    simpa [Flattening.edgeParity, edgePair, Flattening.parity] using h'
  rw [(ZMod.intCast_eq_one_iff_odd).2 hp] at e
  exact one_ne_zero e

/-- The weights `2, -2` satisfy all three sums on the double, but are not orientation signs, so
they give no strong flattening. -/
theorem not_isStrongFlattening_doubled_signs (F : Flattening) :
    ¬ IsStrongFlattening double (![2, -2] : Fin 2 → ℤ) (fun _ => F) := fun h => by
  simpa using h.1.1 (0 : Fin 2)

/-- Real projective space from eight tetrahedra: the boundary of the cross-polytope, whose
tetrahedra are told apart by the signs of their vertices, modulo the antipodal map. -/
def projectiveSpace : OrderedGluing where
  numTet := 8
  partner f := (f.1 ^^^ ![1, 2, 4, 7] f.2, f.2)
  partner_partner := by decide
  partner_ne := by decide
  orientable := ⟨![1, -1, -1, 1, -1, 1, 1, -1], by decide⟩

/-- Parity is asked of every closed normal path, also of one that lies in no link: along the path
through the tetrahedra `0, 1, 3, 7` of projective space it is odd here. -/
theorem not_isStrongFlattening_projectiveSpace (z : PreBloch.Shape) :
    ¬ IsStrongFlattening projectiveSpace (![1, -1, -1, 1, -1, 1, 1, -1] : Fin 8 → ℤ)
      (![⟨z, 0, 0⟩, ⟨z, -1, 0⟩, ⟨z, 1, -1⟩, ⟨z, 0, 0⟩, ⟨z, 0, 1⟩, ⟨z, 0, 0⟩, ⟨z, 0, 0⟩,
        ⟨z, 0, 0⟩] : Fin 8 → Flattening) := by
  intro h
  have := h.2.2.2 3 (![(0, 3, 0), (1, 0, 1), (3, 1, 2), (7, 2, 3)] : Fin 4 → Fin 8 × Fin 4 × Fin 4)
    (fun k => by fin_cases k <;> rfl) (by decide)
  simp [Fin.sum_univ_four, Flattening.edgeParity, edgePair, Flattening.parity] at this

open StrongFlattening in
/-- The sums round the edges are among those along the link curves: signs of an orientation and
flattenings whose log-parameters vanish along all link curves, and whose parities vanish along all
closed normal paths that never turn back, are a strong flattening. -/
theorem isStrongFlattening_of_linkCurves {K : OrderedGluing} {ε : Fin K.numTet → ℤ}
    (hε : K.IsOrientation ε) (F : Fin K.numTet → Flattening)
    (hlink : ∀ (m : ℕ) (γ : Fin (m + 1) → Fin K.numTet × Fin 4 × Fin 4) (a : Fin (m + 1) → Fin 4),
      K.IsLinkCurve γ a →
        ∑ k, OrderedGluing.cornerSign (ε (γ k).1) (a k) (γ k).2.1 (γ k).2.2 • ε (γ k).1 •
          (F (γ k).1).edgeParam (a k) (OrderedGluing.fourth (a k) (γ k).2.1 (γ k).2.2) = 0)
    (hpar : ∀ (m : ℕ) (γ : Fin (m + 1) → Fin K.numTet × Fin 4 × Fin 4), K.IsNormalPath γ →
      (∀ k, (γ k).2.1 ≠ (γ k).2.2) → ∑ k, (F (γ k).1).edgeParity (γ k).2.1 (γ k).2.2 = 0) :
    IsStrongFlattening K ε F := by
  obtain ⟨c, hc⟩ := exists_invariant_potential
    (σ := fun x : (Fin K.numTet × Fin 4) × Fin 3 => (K.partner x.1, x.2))
    (ctx := fun x => (x.1.1, x.1.2.succAbove x.2))
    (Q := fun x => sideLog (F x.1.1) (x.1.2.succAbove x.2) x.1.2)
    (fun x hx => K.partner_ne x.1 (congrArg Prod.fst hx))
    (fun x => Prod.ext (K.partner_partner x.1) rfl) fun m γ hγ => by
      have h := isLinkCurve_of_sides (F := F) hε (x := fun k => (γ k).1) (y := fun k => (γ k).2)
        (fun k => (Prod.ext_iff.1 (hγ k).1).1) (fun k => (Prod.ext_iff.1 (hγ k).1).2)
        fun k => (hγ k).2.2
      exact h.2.trans (hlink m _ _ h.1)
  obtain ⟨g, hg, hg'⟩ := exists_tetrahedron_signs hε hpar
  exact isStrongFlattening_of_potentials hε (fun t a => c (t, a)) g hg (fun f k => hc (f, k)) hg'

/-- The logarithms of the regular shapes. -/
theorem log_regular :
    Complex.log (Complex.exp (Real.pi / 3 * Complex.I)) = Real.pi / 3 * Complex.I ∧
      Complex.log (1 - Complex.exp (Real.pi / 3 * Complex.I)) = -(Real.pi / 3 * Complex.I) ∧
      Complex.log (Complex.exp (-(Real.pi / 3 * Complex.I))) = -(Real.pi / 3 * Complex.I) ∧
      Complex.log (1 - Complex.exp (-(Real.pi / 3 * Complex.I))) = Real.pi / 3 * Complex.I := by
  have hπ := Real.pi_pos
  have key : ∀ θ : ℝ, -Real.pi < θ → θ ≤ Real.pi →
      Complex.log (Complex.exp (θ * Complex.I)) = θ * Complex.I := fun θ h h' =>
    Complex.log_exp (by simpa using h) (by simpa using h')
  have e : Complex.exp (Real.pi / 3 * Complex.I) + Complex.exp (-(Real.pi / 3 * Complex.I)) = 1 := by
    rw [← neg_mul, ← Complex.two_cos, ← Complex.ofReal_ofNat 3, ← Complex.ofReal_div,
      ← Complex.ofReal_cos, Real.cos_pi_div_three]
    norm_num
  have a := key (Real.pi / 3) (by linarith) (by linarith)
  have b := key (-(Real.pi / 3)) (by linarith) (by linarith)
  push_cast at a b
  rw [neg_mul] at b
  exact ⟨a, by rw [← e, add_sub_cancel_left]; exact b, b,
    by rw [← e, add_sub_cancel_right]; exact a⟩

open RogersSheets StrongFlattening in
/-- The regular ideal tetrahedra `(ω; 0, -1)` and `(ω̄; 0, 1)`, `ω = e^(πi/3)`, flatten the
figure-eight gluing strongly. -/
theorem isStrongFlattening_figureEight : ∀ F : Fin 2 → Flattening,
    (F 0).z.1 = Complex.exp (Real.pi / 3 * Complex.I) →
    (F 1).z.1 = Complex.exp (-(Real.pi / 3 * Complex.I)) →
    (F 0).p = 0 → (F 0).q = -1 → (F 1).p = 0 → (F 1).q = 1 →
      IsStrongFlattening figureEight (![1, -1] : Fin 2 → ℤ) F := by
  intro F h₀ h₁ p₀ q₀ p₁ q₁
  obtain ⟨l₀, l₁, m₀, m₁⟩ := log_regular
  refine StrongFlattening.isStrongFlattening_of_potentials ⟨?_, ?_⟩
    (fun t a => ((![![0, 1, 1, 0], ![-1, -2, -2, -1]] : Fin 2 → Fin 4 → ℤ) t a) *
      (Real.pi / 3) * Complex.I) ![1, -1] ?_ ?_ ?_
  · intro t; fin_cases t <;> decide
  · rintro ⟨t, i⟩; fin_cases t <;> fin_cases i <;> simp [figureEight]
  · show ∀ t : Fin 2, (![1, -1] : Fin 2 → ℂ) t * (![1, -1] : Fin 2 → ℂ) t = 1
    intro t; fin_cases t <;> norm_num
  · rintro ⟨t, i⟩ k
    fin_cases t <;> fin_cases i <;> fin_cases k <;>
      simp [figureEight, pair, pairLog, flatFst, flatSnd, Fin.succAbove, h₀, h₁, l₀, l₁, m₀, m₁,
        p₀, q₀, p₁, q₁] <;>
      ring
  · rintro ⟨t, i⟩
    fin_cases t <;> fin_cases i <;> simp [figureEight, sideSign, p₀, q₀, p₁, q₁]

/-- The edges and the parities do not see the link of the cusp: `(ω; -2, 1)` and `(ω̄; 0, 3)` are
no strong flattening of the figure-eight gluing. -/
theorem not_isStrongFlattening_figureEight : ∀ F : Fin 2 → Flattening,
    (F 0).z.1 = Complex.exp (Real.pi / 3 * Complex.I) →
    (F 1).z.1 = Complex.exp (-(Real.pi / 3 * Complex.I)) →
    (F 0).p = -2 → (F 0).q = 1 → (F 1).p = 0 → (F 1).q = 3 →
      ¬ IsStrongFlattening figureEight (![1, -1] : Fin 2 → ℤ) F := by
  intro F h₀ h₁ p₀ q₀ p₁ q₁ h
  obtain ⟨l₀, l₁, m₀, m₁⟩ := log_regular
  have hc : figureEight.IsLinkCurve (m := 2)
      (![((0 : Fin 2), 1, 3), ((1 : Fin 2), 1, 3)] : Fin 2 → Fin 2 × Fin 4 × Fin 4)
      (fun _ => 0) := by
    refine ⟨fun k => ?_, fun k => ⟨?_, 0, ?_, ?_⟩⟩ <;> fin_cases k <;> decide
  have h' := h.2.2.1 1 _ _ hc
  have hf : OrderedGluing.fourth 0 1 3 = 2 := by decide
  have hs : OrderedGluing.cornerSign 1 0 1 3 = -1 ∧ OrderedGluing.cornerSign (-1) 0 1 3 = 1 := by
    decide
  simp [Fin.sum_univ_two, hf, hs, Flattening.edgeParam, edgePair, Flattening.logParam, h₀, h₁,
    l₀, l₁, m₀, m₁, p₀, q₀, p₁, q₁] at h'
  have h'' := congrArg Complex.im h'
  simp at h''
  linarith [Real.pi_pos]

/-- A five-term configuration, as the boundary of a simplex with its alternating signs, has class
zero, and forgetting the integers of a class leaves the signed sum of its shapes. -/
theorem flatteningClass_values :
    (∀ F : Fin 5 → Flattening, IsLiftedFiveTerm F →
      flatteningClass (fun i => (-1) ^ (i : ℕ)) F = 0) ∧
    ∀ {n : ℕ} (ε : Fin n → ℤ) (F : Fin n → Flattening),
      toPreBloch (flatteningClass ε F) = ∑ t, ε t • PreBloch.Group.symbol (F t).z :=
  ⟨fun F hF => FlattenedBlochSanity.symbol_fiveTerm F hF, fun ε F => by
    simp [flatteningClass, map_sum, (FlattenedBlochSanity.nu_symbol _).2]⟩

/-- Opposite signs give the opposite class. -/
theorem flatteningClass_neg : ∀ {n : ℕ} (ε : Fin n → ℤ) (F : Fin n → Flattening),
    flatteningClass (-ε) F = -flatteningClass ε F := by
  intro n ε F
  simp [flatteningClass]

/-! ### Cycles labelled by `PSL(2, ℂ)` -/

open scoped MatrixGroups

/-- Matrices at the corners of the tetrahedra, read up to sign, form a labelling of the gluing when
on any two paired triangles the labels differ by one left factor. -/
def IsLabelling (K : OrderedGluing) (g : Fin K.numTet → Fin 4 → SL(2, ℂ)) : Prop :=
  ∀ f : Fin K.numTet × Fin 4, ∃ A : SL(2, ℂ), ∀ k : Fin 3,
    A * g f.1 (f.2.succAbove k) = g (K.partner f).1 ((K.partner f).2.succAbove k) ∨
      A * g f.1 (f.2.succAbove k) = -g (K.partner f).1 ((K.partner f).2.succAbove k)

/-- The points to which the labels of a tetrahedron send a point at infinity `z`. -/
noncomputable def labelPoints {n : ℕ} (g : Fin n → Fin 4 → SL(2, ℂ)) (z : OnePoint ℂ) (t : Fin n) :
    Fin 4 → OnePoint ℂ :=
  fun i => Hyperbolic.moebiusAtInfinity (g t i) z

open DecoratedSimplex in
/-- A labelling moves a vector over `z` to vectors over the labelled points which agree across the
gluing. -/
theorem exists_labelVectors {K : OrderedGluing} {g : Fin K.numTet → Fin 4 → SL(2, ℂ)}
    (hg : IsLabelling K g) (z : OnePoint ℂ) (h : ∀ t, Function.Injective (labelPoints g z t)) :
    ∃ V : Fin K.numTet → Fin 4 → SignedVec,
      (∀ t a b, a ≠ b → areaSq (V t a) (V t b) ≠ 0) ∧
      (∀ t, (PreBloch.shape _ (h t)).1 =
        CrossRatioCocycle.ratio (V t 0).rep (V t 1).rep (V t 2).rep (V t 3).rep) ∧
      ∀ f, ∃ A : SL(2, ℂ), ∀ k : Fin 3,
        A • V f.1 (f.2.succAbove k) = V (K.partner f).1 ((K.partner f).2.succAbove k) := by
  let v : SignedVec := .mk (PreBloch.coord z) (coord_ne_zero z)
  have hv : v.point = z := (SignedVec.point_mk _ _).trans (pointOf_coord z)
  have hp : ∀ t a, (g t a • v).point = labelPoints g z t a := fun t a => by
    rw [← Hyperbolic.moebiusAtInfinity_point, hv]
    rfl
  have hne : ∀ t a b, a ≠ b → areaSq (g t a • v) (g t b • v) ≠ 0 := fun t a b hab =>
    SignedVec.areaSq_ne_zero (by rw [hp, hp]; exact (h t).ne hab)
  refine ⟨fun t a => g t a • v, hne, fun t => ?_, fun f => (hg f).imp fun A hA k => ?_⟩
  · have e := (Simplex.ofVertices (fun a => g t a • v) (hne t)).shape_eq_crossRatio
    simp only [Simplex.shape, Simplex.ofVertices] at e
    rw [e]
    show _ = PreBloch.crossRatio (g t 0 • v).point (g t 1 • v).point (g t 2 • v).point
      (g t 3 • v).point
    rw [hp, hp, hp, hp]
    rfl
  · show A • g f.1 _ • v = _
    rw [smul_smul]
    rcases hA k with e | e <;> rw [e]
    rw [show -g (K.partner f).1 ((K.partner f).2.succAbove k) =
      (-1 : SL(2, ℂ)) * g (K.partner f).1 ((K.partner f).2.succAbove k) by simp, mul_smul,
      neg_one_smul_signedVec]

open DecoratedSimplex in
/-- For an oriented labelled cycle and each point `z` that its labels separate, the cross ratios
of the labelled points can be flattened strongly, and the class of every such flattening lies in
the extended Bloch group. -/
theorem isStrongFlattening_labelled {K : OrderedGluing} {ε : Fin K.numTet → ℤ}
    (hε : K.IsOrientation ε) {g : Fin K.numTet → Fin 4 → SL(2, ℂ)} (hg : IsLabelling K g)
    (z : OnePoint ℂ) (h : ∀ t, Function.Injective (labelPoints g z t)) :
    (∃ F : Fin K.numTet → Flattening,
      (∀ t, (F t).z = PreBloch.shape _ (h t)) ∧ IsStrongFlattening K ε F) ∧
    ∀ F : Fin K.numTet → Flattening, (∀ t, (F t).z = PreBloch.shape _ (h t)) →
      IsStrongFlattening K ε F → flatteningClass ε F ∈ blochGroup := by
  obtain ⟨V, hne, hsh, hV⟩ := exists_labelVectors hg z h
  let G : Fin K.numTet → Fin 4 → Fin K.numTet → Fin 4 → SL(2, ℂ) → Prop := fun j i j' i' A =>
    K.partner (j, i) = (j', i') ∧ ∀ k : Fin 3, A • V j (i.succAbove k) = V j' (i'.succAbove k)
  constructor
  · obtain ⟨p, q, c, s, hs, hc, hc'⟩ := StrongFlattening.exists_flattening G hne
      (fun j i j' i' A hA => hA.2) (fun t => (PreBloch.shape _ (h t)).1) hsh
    refine ⟨fun t => ⟨PreBloch.shape _ (h t), p t, q t⟩, fun _ => rfl,
      StrongFlattening.isStrongFlattening_of_potentials hε c s hs (fun f k => ?_) fun f => ?_⟩
    · exact (hV f).elim fun A hA => hc _ _ _ _ A ⟨rfl, hA⟩ k
    · exact (hV f).elim fun A hA => hc' _ _ _ _ A ⟨rfl, hA⟩
  · intro F hF hstr
    obtain ⟨c, s, hs, hc, hc'⟩ :=
      StrongFlattening.exists_potentials_of_isStrongFlattening hε hstr
    obtain ⟨σ, -, hσ, hσf⟩ := StrongFlattening.exists_decoration G hne
      (fun j i j' i' A hA => hA.2) (fun t => (F t).z.1)
      (fun t => by rw [hF]; exact hsh t) (fun t => (F t).p) (fun t => (F t).q) c s hs
      (fun j i j' i' A hA k => by simpa only [hA.1] using hc (j, i) k)
      (fun j i j' i' A hA => by simpa only [hA.1] using hc' (j, i))
    show nu _ = 0
    simp only [flatteningClass, map_sum, map_zsmul]
    rw [← sum_wedge_eq_zero numberWedge numberWedge_self σ ε K.partner K.partner_partner hε.2
      fun f => (hV f).elim fun A hA => ⟨A, (hσf _ _ _ _ A ⟨rfl, hA⟩).symm⟩]
    refine Finset.sum_congr rfl fun t _ => congrArg (ε t • ·) ?_
    rw [← Simplex.flatFst_flatP, ← Simplex.flatSnd_flatQ, (hσ t).1, (hσ t).2.1, (hσ t).2.2,
      (FlattenedBlochSanity.nu_symbol _).1]
    simp [numberWedge, Flattening.logParam, RogersSheets.flatFst, RogersSheets.flatSnd]

/-- The translations by `0`, `1`, `2`, `3` label the double and separate the point `0`. -/
theorem exists_labelling :
    ∃ g : Fin double.numTet → Fin 4 → SL(2, ℂ), IsLabelling double g ∧
      (∀ t, Function.Injective (g t)) ∧
      ∃ z, ∀ t, Function.Injective (labelPoints g z t) := by
  let T : Fin 4 → SL(2, ℂ) := fun a => ⟨!![1, ((a : ℕ) : ℂ); 0, 1], by simp⟩
  have e : ∀ a, Hyperbolic.moebiusAtInfinity (T a) ((0 : ℂ) : OnePoint ℂ) =
      (((a : ℕ) : ℂ) : OnePoint ℂ) := fun a => by
    simp [Hyperbolic.moebiusAtInfinity, T, OnePoint.smul_some_eq_ite, Matrix.SpecialLinearGroup.toGL]
  have hinj : ∀ t : Fin double.numTet,
      Function.Injective (labelPoints (fun _ => T) ((0 : ℂ) : OnePoint ℂ) t) := fun t a b hab => by
    simp only [labelPoints, e, OnePoint.coe_eq_coe, Nat.cast_inj] at hab
    exact Fin.ext hab
  refine ⟨fun _ => T, fun f => ⟨1, fun k => Or.inl ?_⟩, fun t a b hab => ?_, _, hinj⟩
  · obtain ⟨hcases, -, -, -, hp₀, hp₁⟩ := sheet_spec
    obtain ⟨t, i⟩ := f
    rcases hcases t with rfl | rfl <;> simp [hp₀, hp₁]
  · exact hinj t (congrArg (Hyperbolic.moebiusAtInfinity · _) hab)

/-- The class of the flattened figure-eight gluing, with `ω = e^(πi/3)`, is
`[ω; 0, -1] - [ω⁻¹; 0, 1]`, whereas the signs `1, 1` would give the sum. -/
theorem flatteningClass_figureEight (w w' : PreBloch.Shape) :
    flatteningClass ![1, -1] (![⟨w, 0, -1⟩, ⟨w', 0, 1⟩] : Fin 2 → Flattening) =
      PreBlochGroup.symbol ⟨w, 0, -1⟩ - PreBlochGroup.symbol ⟨w', 0, 1⟩ := by
  simp [flatteningClass, Fin.sum_univ_two, sub_eq_add_neg]

/-- The order in which the tetrahedra are listed does not matter. -/
theorem flatteningClass_comp_equiv {n : ℕ} (σ : Equiv.Perm (Fin n)) (ε : Fin n → ℤ)
    (F : Fin n → Flattening) : flatteningClass (ε ∘ σ) (F ∘ σ) = flatteningClass ε F :=
  Equiv.sum_comp σ fun t => ε t • PreBlochGroup.symbol (F t)

/-- The class of the flattened figure-eight gluing lies in the extended Bloch group. -/
theorem flatteningClass_figureEight_mem (w w' : PreBloch.Shape)
    (hw : w.1 = Complex.exp (Real.pi / 3 * Complex.I))
    (hw' : w'.1 = Complex.exp (-(Real.pi / 3 * Complex.I))) :
    flatteningClass ![1, -1] (![⟨w, 0, -1⟩, ⟨w', 0, 1⟩] : Fin 2 → Flattening) ∈ blochGroup := by
  obtain ⟨l₀, l₁, m₀, m₁⟩ := log_regular
  have hzero : ∀ (a b : ℤ) (u : ℂ), numberWedge (a • u) (b • u) = 0 := fun a b u => by
    rw [map_zsmul, map_zsmul, AddMonoidHom.smul_apply, numberWedge_self, smul_zero, smul_zero]
  have hF : ∀ (F : Flattening) (a b : ℤ), F.logParam 0 = a • (Real.pi / 3 * Complex.I) →
      F.logParam 1 = b • (Real.pi / 3 * Complex.I) → nu (PreBlochGroup.symbol F) = 0 := by
    intro F a b h₀ h₁
    rw [(FlattenedBlochSanity.nu_symbol F).1, h₀, h₁]
    exact hzero a b _
  show nu _ = 0
  rw [flatteningClass_figureEight, map_sub, hF _ 1 (-2) ?_ ?_, hF _ (-1) 2 ?_ ?_, sub_zero] <;>
    simp [Flattening.logParam, hw, hw', l₀, l₁, m₀, m₁] <;> ring

/-- Only glued shapes can be flattened strongly: on the double the two shapes are equal. -/
theorem shape_eq_of_isStrongFlattening_double (F : Fin double.numTet → Flattening)
    (hF : IsStrongFlattening double signs F) : (F sheet₀).z = (F sheet₁).z := by
  classical
  obtain ⟨-, hne, hs₀, hs₁, -, -⟩ := sheet_spec
  have key : ∀ b : Fin 4, 0 < b →
      (F sheet₀).edgeParam 0 b = (F sheet₁).edgeParam 0 b := fun b hb => by
    have h := hF.2.1 (sheet₀, 0, b) hb
    rw [edgeClass sheet₀ 0 b hb, Finset.sum_pair (fun h => hne (Prod.ext_iff.1 h).1)] at h
    simp [hs₀, hs₁] at h
    exact eq_of_sub_eq_zero (by linear_combination h)
  have hsq : ∀ (x : ℂ) (_ : x ≠ 0) (k : ℤ),
      Complex.exp (2 * (Complex.log x + k * Real.pi * Complex.I)) = x * x := fun x hx k => by
    rw [show 2 * (Complex.log x + k * Real.pi * Complex.I) =
      Complex.log x + Complex.log x + k * (2 * Real.pi * Complex.I) by ring, Complex.exp_add,
      Complex.exp_add, Complex.exp_log hx, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h₀ : (F sheet₀).z.1 * (F sheet₀).z.1 = (F sheet₁).z.1 * (F sheet₁).z.1 := by
    have h := key 1 (by decide)
    simp [Flattening.edgeParam, edgePair, Flattening.logParam] at h
    rw [← hsq _ (F sheet₀).z.2.1 (F sheet₀).p, ← hsq _ (F sheet₁).z.2.1 (F sheet₁).p, h]
  have h₁ : (1 - (F sheet₀).z.1) * (1 - (F sheet₀).z.1) =
      (1 - (F sheet₁).z.1) * (1 - (F sheet₁).z.1) := by
    have h := key 3 (by decide)
    simp [Flattening.edgeParam, edgePair, Flattening.logParam] at h
    rw [← hsq _ (sub_ne_zero.2 (F sheet₀).z.2.2.symm) (-(F sheet₀).q),
      ← hsq _ (sub_ne_zero.2 (F sheet₁).z.2.2.symm) (-(F sheet₁).q)]
    congr 1
    push_cast
    linear_combination -2 * h
  exact Subtype.ext (by linear_combination (h₀ - h₁) / 2)

/-- With all integers zero the parities along a closed normal path of an oriented gluing that
nowhere turns back have sum zero. -/
theorem parity_principal {K : OrderedGluing} {ε : Fin K.numTet → ℤ} (hε : K.IsOrientation ε)
    (F : Fin K.numTet → Flattening) (hp : ∀ t, (F t).p = 0) (hq : ∀ t, (F t).q = 0) {m : ℕ}
    {γ : Fin (m + 1) → Fin K.numTet × Fin 4 × Fin 4} (hγ : K.IsNormalPath γ)
    (hne : ∀ k, (γ k).2.1 ≠ (γ k).2.2) :
    ∑ k, (F (γ k).1).edgeParity (γ k).2.1 (γ k).2.2 = 0 := by
  have h0 : ∀ t i, StrongFlattening.sideExponent (F t) i = 0 := fun t i => by
    fin_cases i <;> simp [StrongFlattening.sideExponent, hp, hq]
  simp only [StrongFlattening.edgeParity_eq _ (hne _), h0, zero_add]
  exact StrongFlattening.sum_sides_eq_zero hε hγ

/-- An alternating form on `ℂ` over `ℤ` that separates the wedge of the two axes. -/
def planeForm : ℂ [⋀^Fin 2]→ₗ[ℤ] ℝ where
  toFun v := (v 0).re * (v 1).im - (v 0).im * (v 1).re
  map_update_add' v i x y := by fin_cases i <;> simp <;> ring
  map_update_smul' v i c x := by fin_cases i <;> simp <;> ring
  map_eq_zero_of_eq' v i j h hij := by
    have h' : v 0 = v 1 := by fin_cases i <;> fin_cases j <;> simp_all
    simp [h', mul_comm]

/-- The value of `ν` at four flattenings with the signs `1, -1, -1, 1`. -/
theorem nu_four (F : Fin 4 → Flattening) :
    nu (flatteningClass ![1, -1, -1, 1] F) =
      exteriorPower.ιMulti ℤ 2 ![(F 0).logParam 0, (F 0).logParam 1] -
        exteriorPower.ιMulti ℤ 2 ![(F 1).logParam 0, (F 1).logParam 1] -
        exteriorPower.ιMulti ℤ 2 ![(F 2).logParam 0, (F 2).logParam 1] +
        exteriorPower.ιMulti ℤ 2 ![(F 3).logParam 0, (F 3).logParam 1] := by
  simp only [← (FlattenedBlochSanity.nu_symbol _).1, flatteningClass, Fin.sum_univ_four,
    map_add, map_zsmul]
  simp [sub_eq_add_neg]

open FiniteTypeFoundations.Whitehead in
/-- The shapes `i, -i, -i, i` of the octahedron of the Whitehead link, with the first integers
`-1, 0, 0, -1`, give a class in the extended Bloch group; with all integers zero they do not. -/
theorem flatteningClass_octahedron : ∀ F : Fin 4 → Flattening,
    (F 0).z.1 = Complex.I → (F 1).z.1 = -Complex.I → (F 2).z.1 = -Complex.I →
    (F 3).z.1 = Complex.I → (∀ t, (F t).q = 0) →
    ((F 0).p = -1 → (F 1).p = 0 → (F 2).p = 0 → (F 3).p = -1 →
        flatteningClass ![1, -1, -1, 1] F ∈ blochGroup) ∧
      ((∀ t, (F t).p = 0) → flatteningClass ![1, -1, -1, 1] F ∉ blochGroup) := by
  intro F z₀ z₁ z₂ z₃ hq
  obtain ⟨l₀, l₁⟩ := log_one_sub_octShape
  constructor
  · intro p₀ p₁ p₂ p₃
    show nu _ = 0
    rw [nu_four]
    have key : ∀ a b : ℂ, exteriorPower.ιMulti ℤ 2 ![a, b] = numberWedge a b := fun _ _ => rfl
    simp only [key]
    generalize ((Real.log 2 / 2 : ℝ) : ℂ) = L at l₀ l₁
    simp [Flattening.logParam, Complex.log_I, Complex.log_neg_I, z₀, z₁, z₂, z₃, p₀, p₁, p₂, p₃, hq,
      l₀, l₁]
    rw [show ((Real.pi : ℂ) / 2 * Complex.I) = (2 : ℤ) • ((Real.pi : ℂ) / 4 * Complex.I) by
      simp; ring]
    rw [show ((Real.pi : ℂ) * Complex.I) = (4 : ℤ) • ((Real.pi : ℂ) / 4 * Complex.I) by
      simp; ring]
    simp only [map_zsmul, AddMonoidHom.smul_apply, numberWedge_self]
    module
  · intro hp h
    have h' := congrArg (exteriorPower.alternatingMapLinearEquiv planeForm)
      (AddMonoidHom.mem_ker.1 h)
    rw [nu_four] at h'
    simp only [map_add, map_sub, map_zero, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      at h'
    obtain ⟨L, hL, hLe⟩ : ∃ L : ℝ, 0 < L ∧ L = Real.log 2 / 2 :=
      ⟨_, div_pos (Real.log_pos one_lt_two) two_pos, rfl⟩
    rw [← hLe] at l₀ l₁
    simp [Flattening.logParam, Complex.log_I, Complex.log_neg_I, z₀, z₁, z₂, z₃, hp, hq, l₀, l₁,
      planeForm] at h'
    nlinarith [mul_pos Real.pi_pos hL]

open FiniteTypeFoundations.Whitehead in
/-- The strong flattening of the octahedron of the Whitehead link has a class in the extended
Bloch group that is not zero: its Bloch–Wigner value is `8 Л(π/4)`. -/
theorem flatteningClass_whitehead :
    IsStrongFlattening octGluing octSign octFlattening ∧
      flatteningClass octSign octFlattening ∈ blochGroup ∧
      FiniteTypeFoundations.blochWignerHom (toPreBloch (flatteningClass octSign octFlattening)) =
        8 * Hyperbolic.lobachevsky (Real.pi / 4) ∧
      flatteningClass octSign octFlattening ≠ 0 := by
  have hval : FiniteTypeFoundations.blochWignerHom (toPreBloch (flatteningClass octSign
      octFlattening)) = 8 * Hyperbolic.lobachevsky (Real.pi / 4) := by
    rw [flatteningClass_values.2, map_sum]
    simp only [map_zsmul]
    rw [Fin.sum_univ_four,
      FiniteTypeFoundations.blochWignerHom_symbol_I (octFlattening 0).z rfl,
      FiniteTypeFoundations.blochWignerHom_symbol_neg_I (octFlattening 1).z rfl,
      FiniteTypeFoundations.blochWignerHom_symbol_neg_I (octFlattening 2).z rfl,
      FiniteTypeFoundations.blochWignerHom_symbol_I (octFlattening 3).z rfl]
    simp [octSign]
    ring
  refine ⟨isStrongFlattening_octFlattening,
    (flatteningClass_octahedron octFlattening rfl rfl rfl rfl fun _ => rfl).1 rfl rfl rfl rfl,
    hval, fun h => ?_⟩
  rw [h] at hval
  simp at hval
  linarith [Hyperbolic.lt_lobachevsky_pi_div_four]

end StrongFlatteningSanity
