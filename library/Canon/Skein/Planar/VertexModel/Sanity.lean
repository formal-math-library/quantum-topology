import Canon.Skein.Planar.VertexModel
import Canon.Skein.Planar.Hadamard.Sanity
import Mathlib.Algebra.Module.PUnit
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open PlanarAlgebra ComplexConjugate

noncomputable section

namespace PlanarAlgebra

variable (K : Type*) [Field K]

/-- The zero planar algebra: every space `Unit`, every `Z(T)` zero. Test datum. -/
def zeroPlanar : PlanarAlgebra K (fun _ => Unit) where
  Z _ := 0
  Z_equiv := by intros; exact heq_of_eq (Subsingleton.elim _ _)
  Z_renumber := by intros; exact heq_of_eq (Subsingleton.elim _ _)
  Z_comp := by intros; exact heq_of_eq (Subsingleton.elim _ _)
  Z_id := by intros; exact heq_of_eq (Subsingleton.elim _ _)

/-- Degenerate case: in the zero planar algebra `0 ∈ P₂` is bi-invertible, with inverse `0` and
`Δ = 1` (every law is an equation in `0`).
Catalogue: qt-def-bi-invertible-element-of-a-planar-algebra. -/
theorem zeroPlanar_isBiInverse : (zeroPlanar K).IsBiInverse () () 1 :=
  ⟨one_ne_zero, fun _ _ _ _ _ _ _ _ => heq_of_eq (Subsingleton.elim _ _),
    fun _ _ _ _ _ _ _ _ _ => heq_of_eq (Subsingleton.elim _ _)⟩

/-- Degenerate case: in the zero planar algebra `0` is gauge equivalent to itself (gauge `0`).
Catalogue: qt-def-gauge-transformation-planar-algebra-bi-invertibles. -/
theorem zeroPlanar_gaugeEquivalent : (zeroPlanar K).GaugeEquivalent () () :=
  ⟨⟨(), 1, zeroPlanar_isBiInverse K⟩, fun _ => (),
    fun _ => ⟨(), fun _ _ _ _ _ _ _ _ => heq_of_eq (Subsingleton.elim _ _)⟩,
    fun _ _ _ _ _ => heq_of_eq (Subsingleton.elim _ _)⟩

variable {K} {V : Colour → Type*} [∀ c, AddCommGroup (V c)] [∀ c, Module K (V c)]
  {P : PlanarAlgebra K V}

/-- The bi-inverse relation is symmetric: `u'` is a bi-inverse of `u` iff `u` is one of `u'`.
Catalogue: qt-def-bi-invertible-element-of-a-planar-algebra. -/
theorem IsBiInverse.symm {u u' : V (.pos 1)} {Δ : K} (h : P.IsBiInverse u u' Δ) :
    P.IsBiInverse u' u Δ := by
  refine ⟨h.1, fun T E y z b hT hE hy => h.2.1 T E y z (!b) hT hE ?_,
    fun T E y z b o hT hE hy => h.2.2 T E y z (!b) o hT hE ?_⟩ <;> cases b <;> simpa using hy

/-- The scalar `Δ` is determined by `u, u'` once one horizontal product tangle exists and the
cup-cap `E` is nonzero.
Catalogue: qt-def-bi-invertible-element-of-a-planar-algebra. -/
theorem IsBiInverse.delta_unique {u u' : V (.pos 1)} {Δ Δ' : K} (h : P.IsBiInverse u u' Δ)
    (h' : P.IsBiInverse u u' Δ') (T E : PlanarTangle)
    (y : ∀ i : Fin T.diagram.n, V (T.discColour i.succ))
    (z : ∀ i : Fin E.diagram.n, V (E.discColour i.succ)) (hT : T.IsHorizontalProduct 0 2)
    (hE : E.IsCupCap) (hy : ∀ i : Fin T.diagram.n, ((i : ℕ) = 0 → y i ≍ u) ∧
      ((i : ℕ) = 1 → y i ≍ u')) (hz : P.Z E z ≠ 0) : Δ = Δ' := by
  have h3 : Δ • P.Z E z = Δ' • P.Z E z :=
    eq_of_heq ((h.2.2 T E y z false false hT hE hy).symm.trans
      (h'.2.2 T E y z false false hT hE hy))
  rw [← sub_eq_zero, ← sub_smul] at h3
  exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hz)

/-- A gauge transform is determined by `u` and the gauge once one gauge tangle exists.
Catalogue: qt-def-gauge-transformation-planar-algebra-bi-invertibles. -/
theorem IsGaugeTransform.unique {u v v' : V (.pos 1)} {g : Fin 4 → V (.pos 0)}
    (h : P.IsGaugeTransform u g v) (h' : P.IsGaugeTransform u g v') (G : PlanarTangle)
    (x : ∀ i : Fin G.diagram.n, V (G.discColour i.succ)) (hG : G.IsCorner)
    (hc : G.diagram.colour 0 = 2) (hx : ∀ i : Fin G.diagram.n, ((i : ℕ) = 0 → x i ≍ u) ∧
      ∀ a : Fin 4, (i : ℕ) = a + 1 → x i ≍ g a) : v = v' :=
  eq_of_heq ((h.2 G x hG hc hx).symm.trans (h'.2 G x hG hc hx))

/-- Equal colours `≠ 0` give equal disc colours (input types), whatever the shading. -/
theorem discColour_eq_of_colour_eq {T T' : PlanarTangle} {i : Fin (T.diagram.n + 1)}
    {i' : Fin (T'.diagram.n + 1)} (h : T.diagram.colour i = T'.diagram.colour i')
    (h0 : T'.diagram.colour i' ≠ 0) : T.discColour i = T'.discColour i' := by
  obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero h0
  simp only [PlanarTangle.discColour, h, hc]

/-- Filling the last disc of `T` with a tangle without internal discs keeps the other discs and
their colours. -/
theorem colour_eq_of_isComposite_last {T S R : PlanarTangle}
    (h : T.IsComposite T.diagram.n S R) (hS : S.diagram.n = 0) :
    R.diagram.n + 1 = T.diagram.n ∧ ∀ (r : Fin (R.diagram.n + 1)) (j : Fin (T.diagram.n + 1)),
      (r : ℕ) = j → R.diagram.colour r = T.diagram.colour j := by
  obtain ⟨T', S', ψ, t, ⟨φ, -, -, hnT, hcT, -⟩, ⟨φ', -, -, hnS, -⟩, -, ht, -, -, -, -, hn, hj, -⟩ :=
    h
  have hn' : R.diagram.n + 1 = T.diagram.n := by omega
  refine ⟨hn', fun r j hrj => ?_⟩
  have hr : (r : ℕ) < T'.diagram.n + 1 := by omega
  have hne : (⟨r, hr⟩ : Fin (T'.diagram.n + 1)) ≠ t := fun e => by
    have := congrArg Fin.val e
    simp only at this
    omega
  have hif : (r : ℕ) = if ((⟨r, hr⟩ : Fin (T'.diagram.n + 1)) : ℕ) < T.diagram.n then (r : ℕ)
      else r + S'.diagram.n - 1 := by
    rw [if_pos (by simp only; omega)]
  rw [(hj ⟨r, hr⟩ r hne hif).2.1, (hcT j ⟨r, hr⟩ hrj.symm).2.1]

/-- Erasing a vertical-strands `1`-box in the last disc (by `Z_comp`): `Z(T)` with the value
`one` of the vertical strands there is `Z(R)` on the other inputs. -/
theorem Z_erase_last {T S R : PlanarTangle} (h : T.IsComposite T.diagram.n S R)
    (hS : S.IsVerticalStrands 1) {one : V (.pos 0)}
    (hone : ∀ (E : PlanarTangle) (z : ∀ i : Fin E.diagram.n, V (E.discColour i.succ)),
      E.IsVerticalStrands 1 → P.Z E z ≍ one)
    (hpos : ∀ j : Fin (T.diagram.n + 1), T.diagram.colour j ≠ 0)
    (x : ∀ j : Fin T.diagram.n, V (T.discColour j.succ))
    (hx : ∀ j : Fin T.diagram.n, (j : ℕ) + 1 = T.diagram.n → x j ≍ one) :
    R.diagram.n + 1 = T.diagram.n ∧ (∀ (r : Fin (R.diagram.n + 1)) (j : Fin (T.diagram.n + 1)),
      (r : ℕ) = j → R.diagram.colour r = T.diagram.colour j) ∧
    ∃ x' : ∀ r : Fin R.diagram.n, V (R.discColour r.succ),
      (∀ (r : Fin R.diagram.n) (j : Fin T.diagram.n), (r : ℕ) = j → x' r ≍ x j) ∧
      P.Z R x' ≍ P.Z T x := by
  obtain ⟨hn, hc⟩ := colour_eq_of_isComposite_last h hS.1
  have hlt : ∀ r : Fin R.diagram.n, (r : ℕ) < T.diagram.n := fun r => by omega
  have e : ∀ r : Fin R.diagram.n,
      V (T.discColour (⟨r, hlt r⟩ : Fin T.diagram.n).succ) = V (R.discColour r.succ) := fun r =>
    congrArg V (discColour_eq_of_colour_eq (hc r.succ _ (by simp)) (hpos _)).symm
  have hrel : ∀ (r : Fin R.diagram.n) (j : Fin T.diagram.n), (r : ℕ) = j →
      cast (e r) (x ⟨r, hlt r⟩) ≍ x j := fun r j hrj => by
    obtain rfl : (⟨r, hlt r⟩ : Fin T.diagram.n) = j := Fin.ext hrj
    exact cast_heq _ _
  refine ⟨hn, hc, fun r => cast (e r) (x ⟨r, hlt r⟩), hrel, ?_⟩
  refine P.Z_comp T S R T.diagram.n h _ x
    (fun j => absurd j.2 (by have := hS.1; omega)) (fun j r hj hr => ?_)
    (fun j => absurd j.2 (by have := hS.1; omega)) fun j hj =>
      (hx j hj).trans (hone S _ hS).symm
  have := j.isLt
  exact hrel r j (by split_ifs at hr <;> omega)

/-- Erasing vertical-strands `1`-boxes from the last disc down, along a chain of composites
`R (a + 1) = R a ∘ S a` (`a < m`), leaves `Z` unchanged. -/
theorem Z_erase_chain {m : ℕ} (S R : ℕ → PlanarTangle)
    (hSR : ∀ a < m, (S a).IsVerticalStrands 1 ∧
      (R a).IsComposite (R a).diagram.n (S a) (R (a + 1))) {one : V (.pos 0)}
    (hone : ∀ (E : PlanarTangle) (z : ∀ i : Fin E.diagram.n, V (E.discColour i.succ)),
      E.IsVerticalStrands 1 → P.Z E z ≍ one) (hn : (R 0).diagram.n = m + 1)
    (hpos : ∀ j : Fin ((R 0).diagram.n + 1), (R 0).diagram.colour j ≠ 0)
    (x : ∀ j : Fin (R 0).diagram.n, V ((R 0).discColour j.succ))
    (hx : ∀ j : Fin (R 0).diagram.n, (j : ℕ) ≠ 0 → x j ≍ one) :
    ∃ x' : ∀ r : Fin (R m).diagram.n, V ((R m).discColour r.succ), (R m).diagram.n = 1 ∧
      (∀ (r : Fin (R m).diagram.n) (j : Fin (R 0).diagram.n), (r : ℕ) = j → x' r ≍ x j) ∧
      P.Z (R m) x' ≍ P.Z (R 0) x := by
  suffices H : ∀ a ≤ m, ∃ x' : ∀ r : Fin (R a).diagram.n, V ((R a).discColour r.succ),
      (R a).diagram.n = m + 1 - a ∧ (∀ j : Fin ((R a).diagram.n + 1), (R a).diagram.colour j ≠ 0) ∧
      (∀ (r : Fin (R a).diagram.n) (j : Fin (R 0).diagram.n), (r : ℕ) = j → x' r ≍ x j) ∧
      P.Z (R a) x' ≍ P.Z (R 0) x by
    obtain ⟨x', hn', -, hrel, hZ⟩ := H m le_rfl
    exact ⟨x', by omega, hrel, hZ⟩
  intro a
  induction a with
  | zero =>
    intro _
    exact ⟨x, by omega, hpos, fun r j h => by obtain rfl := Fin.ext h; rfl, HEq.rfl⟩
  | succ a ih =>
    intro ha
    obtain ⟨xa, hna, hposa, hrela, hZa⟩ := ih (by omega)
    obtain ⟨hS, hc⟩ := hSR a (by omega)
    have hlast : ∀ j : Fin (R a).diagram.n, (j : ℕ) + 1 = (R a).diagram.n → xa j ≍ one :=
      fun j hj => (hrela j ⟨j, by omega⟩ rfl).trans (hx _ (by simp only; omega))
    obtain ⟨hn', hcol, x', hrel', hZ'⟩ := Z_erase_last hc hS hone hposa xa hlast
    refine ⟨x', by omega, fun j => ?_, fun r j hrj => ?_, hZ'.trans hZa⟩
    · rw [hcol j ⟨j, by omega⟩ rfl]
      exact hposa _
    · exact (hrel' r ⟨r, by omega⟩ rfl).trans (hrela _ j hrj)

/-- The trivial gauge `A = B = C = D = 1` leaves `u` unchanged, `1 ∈ P₁` being the value
of every vertical-strands `1`-tangle. The tangles are hypotheses (as in `delta_unique`): each
multiplication `1`-tangle, and each corner tangle of colour `2` after its four `1`-boxes, is an
identity tangle once vertical strands are composed into its last discs; the proof is `Z_comp`
and `Z_id`.
Catalogue: qt-def-gauge-transformation-planar-algebra-bi-invertibles. -/
theorem isGaugeTransform_trivial (u : V (.pos 1)) (one : V (.pos 0))
    (hone : ∀ (E : PlanarTangle) (z : ∀ i : Fin E.diagram.n, V (E.discColour i.succ)),
      E.IsVerticalStrands 1 → P.Z E z ≍ one)
    (hmul : ∀ T : PlanarTangle, T.IsMultiplication 1 → ∃ S R : PlanarTangle,
      S.IsVerticalStrands 1 ∧ T.IsComposite T.diagram.n S R ∧ R.IsIdentity)
    (hcorner : ∀ G : PlanarTangle, G.IsCorner → G.diagram.colour 0 = 2 →
      ∃ S R : ℕ → PlanarTangle, R 0 = G ∧ (∀ a < 4, (S a).IsVerticalStrands 1 ∧
        (R a).IsComposite (R a).diagram.n (S a) (R (a + 1))) ∧ (R 4).IsIdentity) :
    P.IsGaugeTransform u (fun _ => one) u := by
  refine ⟨fun _ => ⟨one, fun T E y z b hT hE hy => ?_⟩, fun G x hG hc hx => ?_⟩
  · obtain ⟨S, R, hS, hTR, hR⟩ := hmul T hT
    have hT2 : T.diagram.n = 2 := hT.1
    have hy' : ∀ j : Fin T.diagram.n, y j ≍ one := fun j => by
      have := j.isLt
      rcases (by omega : (j : ℕ) = 0 ∨ (j : ℕ) = 1) with h | h
      · have := (hy j).1 h
        cases b <;> simpa using this
      · have := (hy j).2 h
        cases b <;> simpa using this
    obtain ⟨hn, -, x', hx', hZ⟩ := Z_erase_last hTR hS hone (fun j => by rw [hT.2.1 j]; omega) y
      fun j _ => hy' j
    have hid := P.Z_id R hR x' ⟨0, by omega⟩
    exact hZ.symm.trans (hid.trans ((hx' _ ⟨0, by omega⟩ rfl).trans (hy' _)))
      |>.trans (hone E z hE).symm
  · obtain ⟨S, R, rfl, hSR, hid⟩ := hcorner G hG hc
    have hn : (R 0).diagram.n = 4 + 1 := by rw [hG.1, hc]
    have hpos : ∀ j : Fin ((R 0).diagram.n + 1), (R 0).diagram.colour j ≠ 0 := fun j => by
      rcases j with ⟨j, hj⟩
      by_cases h0 : j = 0
      · subst h0
        exact hc ▸ two_ne_zero
      by_cases h1 : j = 1
      · subst h1
        rw [show (⟨1, hj⟩ : Fin ((R 0).diagram.n + 1)) = 1 from
          Fin.ext (by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]), hG.2.2.2.1, hc]
        exact two_ne_zero
      rw [(hG.2.2.2.2 (j - 2) ⟨j, hj⟩ (show j = j - 2 + 2 by omega)).1]
      exact one_ne_zero
    have hx1 : ∀ j : Fin (R 0).diagram.n, (j : ℕ) ≠ 0 → x j ≍ one := fun j hj =>
      (hx j).2 ⟨j - 1, by omega⟩ (by simp only; omega)
    obtain ⟨x', hn1, hrel, hZ⟩ := Z_erase_chain S R hSR hone hn hpos x hx1
    exact hZ.symm.trans ((P.Z_id _ hid x' ⟨0, by omega⟩).trans
      ((hrel _ ⟨0, by omega⟩ rfl).trans ((hx _).1 rfl)))

/-- Transport of `0` along an equality of colours. -/
theorem cast_congrArg_zero {a b : Colour} (e : a = b) : cast (congrArg V e) (0 : V a) = 0 := by
  subst e
  rfl

/-- A value heterogeneously equal to `0` is `0`. -/
theorem eq_zero_of_heq_zero {a b : Colour} (e : a = b) {x : V a} {y : V b} (h : x ≍ y)
    (hx : x = 0) : y = 0 := by
  subst e hx
  exact (eq_of_heq h).symm

/-- Non-instance: the zero gauge `A = B = C = D = 0` is no gauge transformation once a
multiplication `1`-tangle exists and the unit of `P₁` (the vertical strands) is nonzero, since
`0` has no inverse in `P₁` (`Z(T)(0, g') = 0` by multilinearity).
Catalogue: qt-def-gauge-transformation-planar-algebra-bi-invertibles. -/
theorem not_isGaugeTransform_zero (u v : V (.pos 1)) (T E : PlanarTangle)
    (hT : T.IsMultiplication 1) (hE : E.IsVerticalStrands 1)
    (z : ∀ i : Fin E.diagram.n, V (E.discColour i.succ)) (hz : P.Z E z ≠ 0) :
    ¬P.IsGaugeTransform u 0 v := by
  rintro ⟨hinv, -⟩
  obtain ⟨g', hg'⟩ := hinv 0
  have hcol : ∀ i : Fin T.diagram.n, Colour.pos 0 = T.discColour i.succ := fun i => by
    simp [PlanarTangle.discColour, hT.2.1]
  let y : ∀ i : Fin T.diagram.n, V (T.discColour i.succ) := fun i =>
    cast (congrArg V (hcol i)) (if (i : ℕ) = 0 then 0 else g')
  have h0 : 0 < T.diagram.n := by rw [hT.1]; omega
  have hy0 : y ⟨0, h0⟩ = 0 := by
    simp only [y]
    exact cast_congrArg_zero (hcol _)
  have h := hg' T E y z false hT hE fun i =>
    ⟨fun hi => (cast_heq _ _).trans (by rw [if_pos hi]; rfl),
      fun hi => (cast_heq _ _).trans (by rw [if_neg (by omega)]; rfl)⟩
  rw [(P.Z T).map_coord_zero ⟨0, h0⟩ hy0] at h
  exact hz (eq_zero_of_heq_zero
    (by simp [PlanarTangle.discColour, hT.2.1, hE.2.1]) h rfl)

end PlanarAlgebra

namespace StarPlanarAlgebra

/-- The zero planar `*`-algebra over `ℂ`. Test datum. -/
def zeroStar : StarPlanarAlgebra ℂ (fun _ => Unit) where
  toPlanarAlgebra := zeroPlanar ℂ
  star _ := 0
  star_star _ _ := Subsingleton.elim _ _
  Z_star := by intros; exact heq_of_eq (Subsingleton.elim _ _)

/-- Degenerate case: in the zero planar `*`-algebra `0 ∈ P₂` is biunitary.
Catalogue: qt-def-biunitary-connection. -/
theorem zeroStar_isBiunitary : zeroStar.IsBiunitary () :=
  ⟨1, zeroPlanar_isBiInverse ℂ⟩

variable {K : Type*} [RCLike K] {V : Colour → Type*} [∀ c, AddCommGroup (V c)]
  [∀ c, Module K (V c)] {P : StarPlanarAlgebra K V}

/-- The adjoint of a biunitary is biunitary (its bi-inverse is `u = u**`).
Catalogue: qt-def-biunitary-connection. -/
theorem IsBiunitary.star {u : V (.pos 1)} (h : P.IsBiunitary u) : P.IsBiunitary (P.star _ u) := by
  obtain ⟨Δ, hΔ⟩ := h
  exact ⟨Δ, by rw [P.star_star]; exact hΔ.symm⟩

/-- A biunitary is bi-invertible.
Catalogue: qt-def-biunitary-connection. -/
theorem IsBiunitary.isBiInvertible {u : V (.pos 1)} (h : P.IsBiunitary u) :
    P.toPlanarAlgebra.IsBiInvertible u :=
  let ⟨Δ, hΔ⟩ := h; ⟨_, Δ, hΔ⟩

end StarPlanarAlgebra

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]

/-- The flip `e_a ⊗ e_b ↦ e_b ⊗ e_a`, the permutation matrix of `Equiv.prodComm`. Test datum. -/
def tensorFlip : Matrix (ι × ι) (ι × ι) K := Equiv.Perm.permMatrix K (Equiv.prodComm ι ι)

omit [Fintype ι] in
/-- Entries of the flip. -/
theorem tensorFlip_apply (p q : ι × ι) :
    (tensorFlip : Matrix (ι × ι) (ι × ι) K) p q = if p.swap = q then 1 else 0 := by
  simp only [tensorFlip, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, Equiv.prodComm_apply]

omit [Fintype ι] in
/-- The flip is its own realignment. -/
theorem realign_tensorFlip : realign (tensorFlip : Matrix (ι × ι) (ι × ι) K) = tensorFlip := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [realign, of_apply, tensorFlip_apply, Prod.swap_prod_mk, Prod.mk.injEq]
  split_ifs <;> simp_all

omit [Fintype ι] in
/-- The flip is its own half turn. -/
theorem halfTurn_tensorFlip : halfTurn (tensorFlip : Matrix (ι × ι) (ι × ι) K) = tensorFlip := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [halfTurn, of_apply, tensorFlip_apply, Prod.swap_prod_mk, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- The flip is an involution. -/
theorem tensorFlip_mul_self : (tensorFlip : Matrix (ι × ι) (ι × ι) K) * tensorFlip = 1 := by
  have h : (Equiv.prodComm ι ι : Equiv.Perm (ι × ι)) * Equiv.prodComm ι ι = 1 :=
    Equiv.ext fun p => Prod.swap_swap p
  rw [tensorFlip, ← permMatrix_mul, h, permMatrix_one]

/-- The flip (the braiding of `Rep`) is a vertex model: its own bi-inverse, with `Δ = 1`.
Catalogue: qt-def-vertex-model. -/
theorem isVertexBiInverse_tensorFlip :
    IsVertexBiInverse (tensorFlip : Matrix (ι × ι) (ι × ι) K) tensorFlip 1 := by
  refine ⟨one_ne_zero, fun v w h => ?_⟩
  obtain ⟨rfl, rfl⟩ : v = tensorFlip ∧ w = tensorFlip := h.elim id id
  rw [halfTurn_tensorFlip, realign_tensorFlip, tensorFlip_mul_self, one_smul]
  exact ⟨rfl, rfl, rfl⟩

/-- Non-instance: for `Q ≥ 2` the identity of `V ⊗ V` is invertible but not a vertex model (its
horizontal square is `Q` times the identity, not a multiple of the cup-cap).
Catalogue: qt-def-vertex-model. -/
theorem not_isVertexModel_one (a b : ι) (hab : a ≠ b) :
    ¬IsVertexModel (1 : Matrix (ι × ι) (ι × ι) K) := by
  rintro ⟨u', Δ, hΔ, h⟩
  obtain ⟨h1, h2, -⟩ := h 1 u' (Or.inl ⟨rfl, rfl⟩)
  rw [one_mul] at h1
  subst h1
  apply hΔ
  simpa [mul_apply, realign, halfTurn, one_apply, hab] using
    (congrFun (congrFun h2 (a, b)) (a, b)).symm

/-- In `P^⊗` (`δ₁ = δ₂ = Q`) the scalar of a bi-inverse is `Δ = 1` whenever `Q ≠ 0` in `K`.
Catalogue: qt-def-vertex-model. -/
theorem IsVertexBiInverse.delta_eq_one {u u' : Matrix (ι × ι) (ι × ι) K} {Δ : K}
    (h : IsVertexBiInverse u u' Δ) (hQ : (Fintype.card ι : K) ≠ 0) : Δ = 1 := by
  obtain ⟨h1, h2, -⟩ := h.2 u u' (Or.inl ⟨rfl, rfl⟩)
  have ht : trace (realign u * realign (halfTurn u')) = trace (u * u') := by
    simp only [trace, diag, mul_apply, realign, halfTurn, of_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have h3 := congrArg trace h2
  rw [ht, h1, trace_smul, trace_one, Fintype.card_prod, Nat.cast_mul, smul_eq_mul] at h3
  exact mul_right_cancel₀ (mul_ne_zero hQ hQ) (h3.symm.trans (one_mul _).symm)

/-- Degenerate case: over the empty spin set every `u` is a vertex model (any `u'`, `Δ = 1`: every
law is an equation between matrices with no entries).
Catalogue: qt-def-vertex-model. -/
theorem isVertexModel_of_isEmpty [IsEmpty ι] (u : Matrix (ι × ι) (ι × ι) K) : IsVertexModel u :=
  ⟨u, 1, one_ne_zero, fun _ _ _ =>
    ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- The flip is a bipermutation matrix.
Catalogue: qt-def-bipermutation-matrix-krishnan-sunder. -/
theorem isBipermutation_tensorFlip : IsBipermutation (tensorFlip : Matrix (ι × ι) (ι × ι) ℂ) := by
  have hs : star (tensorFlip : Matrix (ι × ι) (ι × ι) ℂ) = tensorFlip := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [star_apply, tensorFlip_apply, Prod.swap_prod_mk, Prod.mk.injEq]
    split_ifs <;> simp_all
  exact ⟨⟨Equiv.prodComm ι ι, rfl⟩, 1, by rw [hs]; exact isVertexBiInverse_tensorFlip⟩

/-- Non-instance: for `Q ≥ 2` the identity is a unitary permutation matrix but no bipermutation.
Catalogue: qt-def-bipermutation-matrix-krishnan-sunder. -/
theorem not_isBipermutation_one (a b : ι) (hab : a ≠ b) :
    ¬IsBipermutation (1 : Matrix (ι × ι) (ι × ι) ℂ) :=
  fun ⟨_, Δ, h⟩ => not_isVertexModel_one a b hab ⟨_, Δ, h⟩

/-- Non-instance: minus the flip is biunitary but not a permutation matrix, so no bipermutation.
Catalogue: qt-def-bipermutation-matrix-krishnan-sunder. -/
theorem not_isBipermutation_neg_tensorFlip (a : ι) :
    ¬IsBipermutation (-tensorFlip : Matrix (ι × ι) (ι × ι) ℂ) := by
  rintro ⟨⟨σ, hσ⟩, -⟩
  have h1 : (σ.permMatrix ℂ) (a, a) (σ (a, a)) = 1 := by simp
  have h2 : (-tensorFlip : Matrix (ι × ι) (ι × ι) ℂ) (a, a) (σ (a, a)) =
      -(if (a, a).swap = σ (a, a) then 1 else 0) := by rw [neg_apply, tensorFlip_apply]
  rw [← hσ, h2] at h1
  split_ifs at h1 <;> norm_num at h1

/-- Degenerate case: over the empty spin set every `u` is a bipermutation (the permutation matrix
of the identity, with `star u` a bi-inverse for `Δ = 1`: every law is an equation between
matrices with no entries).
Catalogue: qt-def-bipermutation-matrix-krishnan-sunder. -/
theorem isBipermutation_of_isEmpty [IsEmpty ι] (u : Matrix (ι × ι) (ι × ι) ℂ) :
    IsBipermutation u :=
  ⟨⟨1, Subsingleton.elim _ _⟩, 1, one_ne_zero, fun _ _ _ =>
    ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Degenerate case: with no sites the transfer matrix is the empty product, the `1 × 1`
matrix `1`.
Catalogue: qt-con-transfer-matrix-vertex-spin-model-periodic-boundary-conditio. -/
theorem vertexTransferMatrix_zero {R : Type*} [CommSemiring R] (W : Matrix (ι × ι) (ι × ι) R)
    (i j : Fin 0 → ι) : vertexTransferMatrix W 0 i j = 1 := by
  simp [vertexTransferMatrix]

/-- The weight on two spins equal to `1` exactly when the lower spins `(a, b)` differ and the
upper spins `(c, d)` are both `0`. Test datum. -/
def unitWeight : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ :=
  of fun p q => if p.1 ≠ p.2 ∧ q = (0, 0) then 1 else 0

/-- Two sites: `T(i, j) = W (i₀, i₁) (j₀, j₁) · W (i₁, i₀) (j₁, j₀)`, neighbouring vertices sharing
the spins; for `unitWeight`, `T((0, 1), (0, 0)) = 1` (both vertices read lower spins `≠`).
Catalogue: qt-con-transfer-matrix-vertex-spin-model-periodic-boundary-conditio. -/
theorem vertexTransferMatrix_unitWeight :
    vertexTransferMatrix unitWeight 2 ![0, 1] (fun _ => 0) = 1 := by
  simp only [vertexTransferMatrix, unitWeight, of_apply, Fin.prod_univ_two, finRotate_apply]
  rw [if_pos (by decide), if_pos (by decide), one_mul]

omit [DecidableEq ι] in
/-- The profile matrix is Hermitian entrywise (any `u`). -/
theorem conj_profile_apply (u : Matrix ι ι ℂ) (p q : ι × ι) :
    conj (u.profile p q) = u.profile q p := by
  simp only [profile, map_sum, map_mul, Complex.conj_conj]
  exact Finset.sum_congr rfl fun x _ => by ring

omit [DecidableEq ι] in
/-- The transfer matrix is self-adjoint (any `u`, any `k`): in the proof of Theorem 2.11.8 it is
`δ² σᵤ* F σᵤ`, `F` an orthogonal projection.
Catalogue: qt-con-transfer-matrix-vertex-spin-model-periodic-boundary-conditio. -/
theorem isHermitian_profileTransferMatrix (u : Matrix ι ι ℂ) (k : ℕ) :
    (profileTransferMatrix u k).IsHermitian := by
  refine IsHermitian.ext fun i j => ?_
  simp only [profileTransferMatrix, vertexTransferMatrix, of_apply, smul_apply, smul_eq_mul,
    Complex.star_def, map_prod, map_mul, map_natCast, conj_profile_apply]

/-- For a generalized Hadamard `u` the one-site transfer matrix is the all-ones matrix
(`Q · Prof(u)^{(c, c)}_{(a, a)} = Q Σₓ |uₓₐ|² |uₓ꜀|² = 1`). -/
theorem profileTransferMatrix_one_of_isGeneralizedHadamard {u : Matrix ι ι ℂ}
    (hu : u.IsGeneralizedHadamard) : profileTransferMatrix u 1 = of fun _ _ => 1 := by
  ext i j
  have : Nonempty ι := ⟨i 0⟩
  have hQ : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsq : ∀ x a, u x a * conj (u x a) = (Fintype.card ι : ℂ)⁻¹ := fun x a => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu.2 x a, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast
    rfl
  have hs : ∀ s : Fin 1, finRotate 1 s = s := fun s => Subsingleton.elim _ _
  simp only [profileTransferMatrix, vertexTransferMatrix, of_apply, Fin.prod_univ_one, hs,
    smul_apply, smul_eq_mul, profile]
  rw [Finset.sum_congr rfl fun x _ => show u x (i 0) * conj (u x (i 0)) * conj (u x (j 0)) *
      u x (j 0) = (Fintype.card ι : ℂ)⁻¹ * (Fintype.card ι : ℂ)⁻¹ by
    rw [show u x (i 0) * conj (u x (i 0)) * conj (u x (j 0)) * u x (j 0) =
      u x (i 0) * conj (u x (i 0)) * (u x (j 0) * conj (u x (j 0))) by ring, hsq, hsq],
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- `P₁ᵘ` is the line of constants (Prop. 2.11.12: `T_a` is independent of `a`, `dim P₁ᵘ = 1`),
and it is the `δ² = Q` eigenspace of the one-site transfer matrix of a generalized Hadamard `u`,
as Jones states after Theorem 2.11.8.
Catalogue: qt-con-transfer-matrix-vertex-spin-model-periodic-boundary-conditio. -/
theorem profileTransferMatrix_one_mulVec_eq_iff {u : Matrix ι ι ℂ} (hu : u.IsGeneralizedHadamard)
    (v : (Fin 1 → ι) → ℂ) :
    profileTransferMatrix u 1 *ᵥ v = (Fintype.card ι : ℂ) • v ↔ ∀ i j, v i = v j := by
  rw [profileTransferMatrix_one_of_isGeneralizedHadamard hu]
  have hcard : Fintype.card (Fin 1 → ι) = Fintype.card ι := by simp
  constructor
  · intro h i j
    have : Nonempty ι := ⟨i 0⟩
    have hQ : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hi := congrFun h i
    have hj := congrFun h j
    simp only [mulVec, dotProduct, of_apply, one_mul, Pi.smul_apply, smul_eq_mul] at hi hj
    exact mul_left_cancel₀ hQ (hi.symm.trans hj)
  · intro h
    ext i
    simp only [mulVec, dotProduct, of_apply, one_mul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun j _ => h j i, Finset.sum_const, Finset.card_univ, hcard,
      nsmul_eq_mul]

end Matrix

namespace PlanarAlgebra

/-- The identity of `ℂ` is an orientation-preserving diffeomorphism. -/
theorem isOrientedDiffeo_homeomorph_refl : IsOrientedDiffeo (Homeomorph.refl ℂ) := by
  refine ⟨contDiff_id, contDiff_id, fun z => ?_⟩
  have h : fderiv ℝ (⇑(Homeomorph.refl ℂ)) z = ContinuousLinearMap.id ℝ ℂ := fderiv_id
  rw [h, ContinuousLinearMap.coe_id, LinearMap.det_id]
  exact zero_lt_one

/-- No strings. Test datum. -/
def noStrings : CurveSystem where
  m := 0
  l := 0
  curve := fun s => by rcases s with a | a <;> exact a.elim0
  smooth := fun s => by rcases s with a | a <;> exact a.elim0
  regular := fun s => by rcases s with a | a <;> exact a.elim0
  injOn_arc := fun a => a.elim0
  periodic := fun c => c.elim0
  injOn_loop := fun c => c.elim0
  disjoint := fun s => by rcases s with a | a <;> exact a.elim0

/-- The diagram with no internal discs, no marks and no strings. Test datum. -/
def emptyWhiteDiagram : PlanarDiagram where
  n := 0
  chart := fun _ => Homeomorph.refl ℂ
  chart_diffeo := fun _ => isOrientedDiffeo_homeomorph_refl
  chart_zero := rfl
  inside := fun i => i.elim0
  disjoint := fun i => i.elim0
  colour := fun _ => 0
  marks := fun _ => ∅
  card_marks := fun _ => by simp
  marks_sub := fun _ => by simp
  curves := noStrings
  interior := fun z hz => by
    obtain ⟨hz, -⟩ := hz
    simp only [CurveSystem.support, Set.mem_iUnion] at hz
    obtain ⟨s, -⟩ := hz
    rcases s with a | a <;> exact a.elim0
  transversal := fun x => x.1.elim0
  ends := ⟨fun x => x.1.elim0, fun x => x.1.elim0, fun p ⟨i, hi⟩ => by simp at hi⟩

/-- The empty white `0`-tangle: no internal discs, no strings, no black region. Test datum. -/
def emptyWhiteTangle : PlanarTangle where
  diagram := emptyWhiteDiagram
  black := ∅
  black_sub := Set.empty_subset _
  black_union := fun _ hx => hx.elim
  alternate := by
    intro x hx y hy hne
    have hc : emptyWhiteDiagram.complement = Metric.ball 0 1 := by
      ext z
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      rintro (hs | hs)
      · simp only [CurveSystem.support, Set.mem_iUnion] at hs
        obtain ⟨s, -⟩ := hs
        rcases s with a | a <;> exact a.elim0
      · obtain ⟨i, -⟩ := Set.mem_iUnion.1 hs
        exact i.elim0
    have hp : IsPreconnected emptyWhiteDiagram.complement := by
      rw [hc]
      exact (convex_ball (0 : ℂ) 1).isPreconnected
    rw [hp.connectedComponentIn hx, hp.connectedComponentIn hy] at hne
    exact absurd rfl hne
  star := fun _ => ∅
  star_zero := fun _ _ => rfl
  star_spec := fun _ h => (h rfl).elim

/-- Value fact: the empty `0`-tangle is the vertical-strands identity of `P₀` (`k = 0`: no discs,
no strings), and it is not the identity of `P₁` (its outer colour is `0`, not `1`); this rules
out both the always-true and the always-false value.
Catalogue: qt-def-bi-invertible-element-of-a-planar-algebra. -/
theorem isVerticalStrands_emptyWhiteTangle :
    emptyWhiteTangle.IsVerticalStrands 0 ∧ ¬emptyWhiteTangle.IsVerticalStrands 1 :=
  ⟨⟨rfl, rfl, rfl, fun a ha => absurd ha (Nat.not_lt_zero a)⟩,
    fun h => (show (0 : ℕ) ≠ 1 by norm_num) h.2.1⟩

/-- Catalogue: qt-def-bi-invertible-element-of-a-planar-algebra. -/
theorem not_isCupCap_emptyWhiteTangle : ¬emptyWhiteTangle.IsCupCap :=
  fun h => (show (0 : ℕ) ≠ 2 by norm_num) h.2.1

/-- Catalogue: qt-def-bi-invertible-element-of-a-planar-algebra. -/
theorem not_isHorizontalProduct_emptyWhiteTangle :
    ¬emptyWhiteTangle.IsHorizontalProduct 0 2 ∧ ¬emptyWhiteTangle.IsHorizontalProduct 2 0 :=
  ⟨fun h => (show (0 : ℕ) ≠ 2 by norm_num) h.1, fun h => (show (0 : ℕ) ≠ 2 by norm_num) h.1⟩

/-- Value fact: in the zero planar algebra over `ℚ`, `0` is a bi-inverse of `0` with `Δ = 1` but
not with `Δ = 0`; this rules out both the always-true and the always-false value.
Catalogue: qt-def-bi-invertible-element-of-a-planar-algebra. -/
theorem isBiInverse_zeroPlanar_one_not_zero :
    (zeroPlanar ℚ).IsBiInverse () () 1 ∧ ¬(zeroPlanar ℚ).IsBiInverse () () 0 :=
  ⟨zeroPlanar_isBiInverse ℚ, fun h => h.1 rfl⟩

/-- Value fact: in the zero planar algebra over `ℚ`, `0 ∈ P₀` is inverse to `0`; this rules out
the always-false value. The always-true value is excluded, under hypotheses on the input `P`, by
`isInverse_zeroPlanar_and_not_isInverse_zero` below.
Catalogue: qt-def-bi-invertible-element-of-a-planar-algebra. -/
theorem zeroPlanar_isInverse : (zeroPlanar ℚ).IsInverse 0 () () :=
  fun _ _ _ _ _ _ _ _ => heq_of_eq (Subsingleton.elim _ _)

/-- Value fact: in the zero planar algebra over `ℚ`, `0 ∈ P₂` is bi-invertible; this rules out the
always-false value. The always-true value is excluded, under hypotheses on the input `P`, by
`isBiInvertible_zeroPlanar_and_not_isBiInvertible_zero` below.
Catalogue: qt-def-bi-invertible-element-of-a-planar-algebra. -/
theorem zeroPlanar_isBiInvertible : (zeroPlanar ℚ).IsBiInvertible () :=
  ⟨(), 1, zeroPlanar_isBiInverse ℚ⟩

variable {K : Type*} [Field K] {V : Colour → Type*} [∀ c, AddCommGroup (V c)]
  [∀ c, Module K (V c)] {P : PlanarAlgebra K V}

/-- Value fact: `0 ∈ P₀` is inverse to `0` in the zero planar algebra over `ℚ`, and `0 ∈ P_{k+1}`
is inverse to nothing in a planar algebra `P` whose unit of `P_{k+1}` (the value of a
vertical-strands tangle) is nonzero and which has a multiplication tangle; this rules out both
constant values, the second part under hypotheses on the input `P`.
Catalogue: qt-def-bi-invertible-element-of-a-planar-algebra. -/
theorem isInverse_zeroPlanar_and_not_isInverse_zero {k : ℕ} (x' : V (.pos k))
    (T E : PlanarTangle) (hT : T.IsMultiplication (k + 1)) (hE : E.IsVerticalStrands (k + 1))
    (z : ∀ i : Fin E.diagram.n, V (E.discColour i.succ)) (hz : P.Z E z ≠ 0) :
    (zeroPlanar ℚ).IsInverse 0 () () ∧ ¬P.IsInverse k 0 x' := by
  refine ⟨fun _ _ _ _ _ _ _ _ => heq_of_eq (Subsingleton.elim _ _), fun hg' => ?_⟩
  have hcol : ∀ i : Fin T.diagram.n, Colour.pos k = T.discColour i.succ := fun i => by
    simp [PlanarTangle.discColour, hT.2.1]
  let y : ∀ i : Fin T.diagram.n, V (T.discColour i.succ) := fun i =>
    cast (congrArg V (hcol i)) (if (i : ℕ) = 0 then 0 else x')
  have h0 : 0 < T.diagram.n := by rw [hT.1]; omega
  have hy0 : y ⟨0, h0⟩ = 0 := by
    simp only [y]
    exact cast_congrArg_zero (hcol _)
  have h := hg' T E y z false hT hE fun i =>
    ⟨fun hi => (cast_heq _ _).trans (by rw [if_pos hi]; rfl),
      fun hi => (cast_heq _ _).trans (by rw [if_neg (by omega)]; rfl)⟩
  rw [(P.Z T).map_coord_zero ⟨0, h0⟩ hy0] at h
  exact hz (eq_zero_of_heq_zero
    (by simp [PlanarTangle.discColour, hT.2.1, hE.2.1]) h rfl)

/-- Value fact: `0 ∈ P₂` is bi-invertible in the zero planar algebra over `ℚ`, and not
bi-invertible in a planar algebra `P` with a multiplication `2`-tangle and a nonzero unit of `P₂`;
this rules out both constant values, the second part under hypotheses on the input `P`.
Catalogue: qt-def-bi-invertible-element-of-a-planar-algebra. -/
theorem isBiInvertible_zeroPlanar_and_not_isBiInvertible_zero (T E : PlanarTangle)
    (hT : T.IsMultiplication 2) (hE : E.IsVerticalStrands 2)
    (z : ∀ i : Fin E.diagram.n, V (E.discColour i.succ)) (hz : P.Z E z ≠ 0) :
    (zeroPlanar ℚ).IsBiInvertible () ∧ ¬P.IsBiInvertible 0 :=
  ⟨⟨(), 1, zeroPlanar_isBiInverse ℚ⟩, fun ⟨u', _, h⟩ =>
    (isInverse_zeroPlanar_and_not_isInverse_zero (k := 1) u' T E hT hE z hz).2 h.2.1⟩

/-- Value fact: `0` is gauge equivalent to `0` in the zero planar algebra over `ℚ`, and `0` is
gauge equivalent to nothing in a planar algebra `P` with a multiplication `2`-tangle and a
nonzero unit of `P₂` (it is not bi-invertible there); this rules out both constant values, the
second part under hypotheses on the input `P`.
Catalogue: qt-def-gauge-transformation-planar-algebra-bi-invertibles. -/
theorem gaugeEquivalent_zeroPlanar_and_not_gaugeEquivalent_zero (v : V (.pos 1))
    (T E : PlanarTangle) (hT : T.IsMultiplication 2) (hE : E.IsVerticalStrands 2)
    (z : ∀ i : Fin E.diagram.n, V (E.discColour i.succ)) (hz : P.Z E z ≠ 0) :
    (zeroPlanar ℚ).GaugeEquivalent () () ∧ ¬P.GaugeEquivalent 0 v :=
  ⟨zeroPlanar_gaugeEquivalent ℚ, fun h =>
    (isBiInvertible_zeroPlanar_and_not_isBiInvertible_zero T E hT hE z hz).2 h.1⟩

/-- Value fact: for a bi-invertible `u`, if every bi-inverse `u'` of `u` has a `σ`-value at `x`
(the labels `u, u'` met alternately), then `σ_u(x)` is one of them, for a bi-inverse of `u`.
Catalogue: qt-def-the-shift-endomorphism-sigma-u. -/
theorem isSigmaShift_sigmaShiftOfBiInvertible (u : V (.pos 1)) (hu : P.IsBiInvertible u) (k : ℕ)
    (x : V (Colour.ofNat k))
    (h : ∀ (u' : V (.pos 1)) (Δ : K), P.IsBiInverse u u' Δ → ∃ y, P.IsSigmaShift u u' k x y) :
    ∃ (u' : V (.pos 1)) (Δ : K), P.IsBiInverse u u' Δ ∧
      P.IsSigmaShift u u' k x (P.sigmaShiftOfBiInvertible u hu k x) := by
  obtain ⟨Δ, hΔ⟩ := Classical.choose_spec hu
  exact ⟨_, Δ, hΔ, Classical.epsilon_spec (h _ Δ hΔ)⟩

/-- Value fact: on `P₀` the shift of a bi-invertible `u` is a `σ`-value `σ_u(x)` for a bi-inverse
of `u`, for every `x` (a `σ`-tangle on `P₀` exists) (the labels are not met on P₀; a free form of the definition
satisfies this too).
Catalogue: qt-def-the-shift-endomorphism-sigma-u. -/
theorem isSigmaShift_sigmaShiftOfBiInvertible_zero (u : V (.pos 1)) (hu : P.IsBiInvertible u)
    (x : V (Colour.ofNat 0)) :
    ∃ (u' : V (.pos 1)) (Δ : K), P.IsBiInverse u u' Δ ∧
      P.IsSigmaShift u u' 0 x (P.sigmaShiftOfBiInvertible u hu 0 x) := by
  refine isSigmaShift_sigmaShiftOfBiInvertible u hu 0 x fun u' _ _ => ?_
  obtain ⟨T, hT⟩ := exists_isSigmaTangle_zero
  have hc : ∀ i : Fin T.diagram.n, T.discColour i.succ = Colour.ofNat 0 := by
    intro i
    have hi : i.succ = ⟨1, by have := hT.1; omega⟩ := Fin.ext (by have := hT.1; simp; omega)
    rw [hi]
    exact (hT.2.2.2.2 0 ⟨1, by have := hT.1; omega⟩ rfl).1
  refine ⟨cast (congrArg V hT.2.2.1) (P.Z T fun i => cast (congrArg V (hc i)).symm x), T,
    fun i => cast (congrArg V (hc i)).symm x, hT, fun i => ⟨fun _ => cast_heq _ _,
    fun hi => absurd (show (i : ℕ) = 0 by have := i.isLt; have := hT.1; omega) hi⟩,
    (cast_heq _ _).symm⟩

end PlanarAlgebra

namespace StarPlanarAlgebra

/-- Value fact: `0 ∈ P₂` is biunitary in the zero planar `*`-algebra, and not biunitary in a
planar `*`-algebra `P` with a multiplication `2`-tangle and a nonzero unit of `P₂` (it is not
bi-invertible there); this rules out both constant values, the second part under hypotheses on
the input `P`.
Catalogue: qt-def-biunitary-connection. -/
theorem isBiunitary_zeroStar_and_not_isBiunitary_zero {K : Type*} [RCLike K]
    {V : Colour → Type*} [∀ c, AddCommGroup (V c)] [∀ c, Module K (V c)]
    (P : StarPlanarAlgebra K V) (T E : PlanarTangle) (hT : T.IsMultiplication 2)
    (hE : E.IsVerticalStrands 2) (z : ∀ i : Fin E.diagram.n, V (E.discColour i.succ))
    (hz : P.Z E z ≠ 0) : zeroStar.IsBiunitary () ∧ ¬P.IsBiunitary 0 :=
  ⟨zeroStar_isBiunitary, fun h =>
    (PlanarAlgebra.isBiInvertible_zeroPlanar_and_not_isBiInvertible_zero T E hT hE z hz).2
      h.isBiInvertible⟩

end StarPlanarAlgebra

namespace Matrix

/-- The matrix unit of `P₂^⊗` on two spins with its one nonzero entry at `((0, 1), (0, 0))`.
Test datum. -/
def unitZeroOne : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ :=
  of fun p q => if p = (0, 1) ∧ q = (0, 0) then 1 else 0

/-- Value fact: the realignment of `unitZeroOne` has entry `1` at `((0, 0), (1, 0))` and `0` at
`((0, 1), (0, 0))` (where `unitZeroOne` has its `1`); this rules out the zero map and the identity.
Catalogue: qt-def-vertex-model. -/
theorem realign_unitZeroOne :
    realign unitZeroOne (0, 0) (1, 0) = 1 ∧ realign unitZeroOne (0, 1) (0, 0) = 0 := by
  simp [realign, unitZeroOne]

/-- Value fact: the half turn of `unitZeroOne` has entry `1` at `((0, 0), (1, 0))` and `0` at
`((0, 1), (0, 0))` (where `unitZeroOne` has its `1`); this rules out the zero map and the identity.
Catalogue: qt-def-vertex-model. -/
theorem halfTurn_unitZeroOne :
    halfTurn unitZeroOne (0, 0) (1, 0) = 1 ∧ halfTurn unitZeroOne (0, 1) (0, 0) = 0 := by
  simp [halfTurn, unitZeroOne]

end Matrix
