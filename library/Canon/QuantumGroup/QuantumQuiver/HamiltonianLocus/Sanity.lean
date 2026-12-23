/-
Tests for the action, the moment map, its fibres and stability on the open locus of a quiver.
-/
import Canon.Lemmas.ShortProofs.QuiverReduction.MomentChart
import Canon.Models.FurtherNotions.QuantumQuiver.ChangeOfBasis
import Canon.QuantumGroup.QuantumQuiver.Action.Sanity
import Canon.QuantumGroup.QuantumQuiver.FramedLocus.Sanity
import Canon.QuantumGroup.QuantumQuiver.HamiltonianLocus

/-!
# Tests for the Hamiltonian `GL_d`-variety `M_fr(Q, d)°`

The moment map is given by (5.1) for one arrow, a loop, a path and two parallel arrows, its values
are invertible matrices with determinants of product one, and a change of basis conjugates them.
The points of its fibres are those with the given values; over one they are the pairs with
`x x' = 0` for an arrow between lines and the commuting pairs for a loop.

The action is the derivative of the action of the group `GL_d` on the points.  It takes the matrix
`X` of an arrow to `uᵀ X - X uᵀ`, each term at its end of the arrow, so that the trace of an arrow
followed by its reverse and that of a loop are invariant functions.

For an arrow between lines and `θ = (1, -1)` a point is stable exactly when the arrow is not zero,
for `θ = (-1, 1)` when the reverse is not zero, and such points exist; a loop on a line is always
stable at `θ = 0` and never at `θ ≠ 0`; the zero representation and a sum of two lines are not
stable; a loop on a plane is stable at `θ = 0` when it is simple, and for every quiver stable at
`θ = 0` means simple.  Stability does not depend on the bases.
-/

noncomputable section

namespace QuantumGroup.HamiltonianLocusSanity

open SourceTargetQuiver Matrix

section Factor

variable {k : Type*} [CommRing k] {Q : SourceTargetQuiver} [Fintype Q.I₁] {d : Q.I₀ → ℕ}

/-- The coordinate matrix of an arrow of `Q`. -/
abbrev forth (k : Type*) [CommRing k] (Q : SourceTargetQuiver) [Fintype Q.I₁] (d : Q.I₀ → ℕ)
    (e : Q.I₁) : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) (FramedLocusRing k Q d) :=
  FramedLocusRing.gen k Q d (.inl e)

/-- The coordinate matrix of the reverse of an arrow of `Q`. -/
abbrev back (k : Type*) [CommRing k] (Q : SourceTargetQuiver) [Fintype Q.I₁] (d : Q.I₀ → ℕ)
    (e : Q.I₁) : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) (FramedLocusRing k Q d) :=
  FramedLocusRing.gen k Q d (.inr e)

/-- Both composites at an arrow have `1` plus them invertible. -/
theorem isUnit_composites (e : Q.I₁) :
    IsUnit (1 + forth k Q d e * back k Q d e).det ∧
      IsUnit (1 + back k Q d e * forth k Q d e).det := by
  have h := (FramedLocusSanity.aeval_locusDeterminant (IsScalarTower.toAlgHom k _
    (Localization.Away (locusDeterminant k Q d))) (FramedLocusRing.gen k Q d)
    fun _ _ _ => rfl).1 (IsLocalization.Away.algebraMap_isUnit _) e
  exact ⟨h, by rw [Matrix.det_one_add_mul_comm]; exact h⟩

end Factor

section Values

variable {k : Type*} [CommRing k]

/-- **The formula (5.1) for one arrow**, in any dimensions.  For the linear maps `L` of the arrow
and `L'` of its reverse, the transposes of the coordinate matrices, the value is `1 + L' L` where
the arrow starts and the inverse of `1 + L L'` where it ends. -/
theorem momentMap_arrow (d : Fin 2 → ℕ) :
    let L : Matrix (Fin (d 1)) (Fin (d 0)) (FramedLocusRing k oneArrow d) :=
      (forth k oneArrow d 0)ᵀ
    let L' : Matrix (Fin (d 0)) (Fin (d 1)) (FramedLocusRing k oneArrow d) :=
      (back k oneArrow d 0)ᵀ
    (FramedLocusRing.momentMap k oneArrow d 0)ᵀ = 1 + L' * L ∧
      (FramedLocusRing.momentMap k oneArrow d 1)ᵀ * (1 + L * L') = 1 := by
  intro L L'
  have h := (isUnit_composites (k := k) (Q := oneArrow) (d := d) 0).2
  have h0 : FramedLocusRing.momentMap k oneArrow d 0 =
      1 + forth k oneArrow d 0 * back k oneArrow d 0 := by
    ext i j
    simp [FramedLocusRing.momentMap, atVertexMatrix, momentFactor]
  have h1 : FramedLocusRing.momentMap k oneArrow d 1 =
      (1 + back k oneArrow d 0 * forth k oneArrow d 0)⁻¹ := by
    ext i j
    simp [FramedLocusRing.momentMap, atVertexMatrix, momentFactor]
    rfl
  refine ⟨by rw [h0]; simp [L, L', Matrix.transpose_mul], ?_⟩
  have e : 1 + L * L' = (1 + back k oneArrow d 0 * forth k oneArrow d 0)ᵀ := by
    simp [L, L', Matrix.transpose_mul]
  rw [e, h1, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ h, Matrix.transpose_one]

/-- At a loop the value is the inverse of `1 + L L'` times `1 + L' L`, in the order of the
transposes, so that it is one exactly for commuting maps. -/
theorem momentMap_loop (N : ℕ) :
    let X : Matrix (Fin N) (Fin N) (FramedLocusRing k oneLoop fun _ => N) :=
      forth k oneLoop (fun _ => N) 0
    let X' : Matrix (Fin N) (Fin N) (FramedLocusRing k oneLoop fun _ => N) :=
      back k oneLoop (fun _ => N) 0
    (1 + X' * X) * FramedLocusRing.momentMap k oneLoop (fun _ => N) 0 = 1 + X * X' := by
  intro X X'
  have h := (isUnit_composites (k := k) (Q := oneLoop) (d := fun _ => N) 0).2
  have h0 : FramedLocusRing.momentMap k oneLoop (fun _ => N) 0 =
      (1 + X' * X)⁻¹ * (1 + X * X') := by
    ext i j
    simp [FramedLocusRing.momentMap, atVertexMatrix, momentFactor, X, X']
  rw [h0]
  exact Matrix.mul_nonsing_inv_cancel_left _ _ h

/-- At the middle of a path of two arrows the value is `1 + L' L` for the arrow that starts there
times the inverse of `1 + L L'` for the one that ends there, and two parallel arrows count in
descending order where they start. -/
theorem momentMap_two (N : ℕ) :
    (let Q : SourceTargetQuiver := ⟨Fin 3, Fin 2, ![0, 1], ![1, 2]⟩
      let X : Fin 2 → Matrix (Fin N) (Fin N) (FramedLocusRing k Q fun _ => N) := fun e =>
        forth k Q (fun _ => N) e
      let X' : Fin 2 → Matrix (Fin N) (Fin N) (FramedLocusRing k Q fun _ => N) := fun e =>
        back k Q (fun _ => N) e
      FramedLocusRing.momentMap k Q (fun _ => N) 1 * (1 + X' 0 * X 0) = 1 + X 1 * X' 1) ∧
    let Q : SourceTargetQuiver := ⟨Fin 2, Fin 2, fun _ => 0, fun _ => 1⟩
    let X : Fin 2 → Matrix (Fin N) (Fin N) (FramedLocusRing k Q fun _ => N) := fun e =>
      forth k Q (fun _ => N) e
    let X' : Fin 2 → Matrix (Fin N) (Fin N) (FramedLocusRing k Q fun _ => N) := fun e =>
      back k Q (fun _ => N) e
    FramedLocusRing.momentMap k Q (fun _ => N) 0 = (1 + X 1 * X' 1) * (1 + X 0 * X' 0) := by
  have hsort : ((Finset.univ : Finset (Fin 2)).sort) = [0, 1] := Fin.sort_univ 2
  constructor
  · intro Q X X'
    have h := (isUnit_composites (k := k) (Q := Q) (d := fun _ => N) 0).2
    have h0 : FramedLocusRing.momentMap k Q (fun _ => N) 1 =
        (1 + X 1 * X' 1) * (1 + X' 0 * X 0)⁻¹ := by
      ext i j
      simp [FramedLocusRing.momentMap, atVertexMatrix, momentFactor, X, X', Q, hsort]
    rw [h0]
    exact Matrix.nonsing_inv_mul_cancel_right _ _ h
  · intro Q X X'
    ext i j
    simp [FramedLocusRing.momentMap, atVertexMatrix, momentFactor, X, X', Q, hsort]

end Values

section Determinant

variable {k : Type*} [CommRing k] {Q : SourceTargetQuiver} [Fintype Q.I₁] {d : Q.I₀ → ℕ}

/-- The factors of an arrow and of its reverse have inverse determinants. -/
theorem det_momentFactor_mul (e : Q.I₁) :
    (momentFactor k Q d (.inr e)).det * (momentFactor k Q d (.inl e)).det = 1 := by
  have h := (isUnit_composites (k := k) (Q := Q) (d := d) e).2
  have e₁ : (momentFactor k Q d (.inl e)).det = (1 + back k Q d e * forth k Q d e).det :=
    Matrix.det_one_add_mul_comm (forth k Q d e) (back k Q d e)
  have e₂ : (momentFactor k Q d (.inr e)).det =
      Ring.inverse (1 + back k Q d e * forth k Q d e).det := Matrix.det_nonsing_inv _
  rw [e₁, e₂, Ring.inverse_mul_cancel _ h]

variable [DecidableEq Q.I₀] [LinearOrder Q.I₁]

/-- The determinants of the values at all vertices have product one.  So fibres over scalars `g`
ask for `∏ g_v ^ d_v = 1`. -/
theorem prod_det_momentMap [Fintype Q.I₀] :
    ∏ v, (FramedLocusRing.momentMap k Q d v).det = 1 := by
  have swap : ∀ (l : List (Q.I₁ ⊕ Q.I₁)) (g : Q.I₀ → Q.I₁ ⊕ Q.I₁ → FramedLocusRing k Q d),
      ∏ v, (l.map (g v)).prod = (l.map fun a => ∏ v, g v a).prod := fun l g => by
    induction l with
    | nil => simp
    | cons a l ih => simp [Finset.prod_mul_distrib, ih]
  have key : ∀ a, ∏ v, (if h : Q.doubledSource a = v then
      atVertexMatrix h (momentFactor k Q d a) else 1).det = (momentFactor k Q d a).det := by
    intro a
    rw [Finset.prod_eq_single (Q.doubledSource a) (fun v _ hv => by rw [dif_neg hv.symm, det_one])
      (by simp), dif_pos rfl]
    rfl
  have one : ∀ l : List Q.I₁, ((l.flatMap fun e => [Sum.inr e, Sum.inl e]).map fun a =>
      (momentFactor k Q d a).det).prod = 1 := fun l => by
    induction l with
    | nil => simp
    | cons e l ih => simpa [ih] using det_momentFactor_mul e
  simp only [FramedLocusRing.momentMap, ← Matrix.coe_detMonoidHom, map_list_prod, List.map_map]
  rw [swap]
  refine Eq.trans (congrArg List.prod (List.map_congr_left fun a _ => ?_)) (one _)
  exact key a

/-- So the values of the moment map are invertible matrices. -/
theorem isUnit_momentMap [Fintype Q.I₀] (v : Q.I₀) :
    IsUnit (FramedLocusRing.momentMap k Q d v).det :=
  isUnit_of_dvd_one ((Finset.dvd_prod_of_mem _ (Finset.mem_univ v)).trans
    (dvd_of_eq prod_det_momentMap))

end Determinant

section Equivariance

variable {k : Type*} [CommRing k] {Q : SourceTargetQuiver} [Fintype Q.I₁] {d : Q.I₀ → ℕ}
  {B : Type*} [CommRing B] [Algebra k B] (φ ψ : FramedLocusRing k Q d →ₐ[k] B)
  (g : ∀ v, Matrix.GeneralLinearGroup (Fin (d v)) B)

/-- The point `ψ` over `B` is `φ` after the change of basis `g`, on row vectors. -/
def IsMovedTo : Prop :=
  ∀ a, (FramedLocusRing.gen k Q d a).map ψ = (g (Q.doubledSource a)).1 *
    (FramedLocusRing.gen k Q d a).map φ * (g (Q.doubledTarget a))⁻¹.1

variable {φ ψ g}

/-- A change of basis conjugates the factors of the moment map. -/
theorem map_momentFactor (h : IsMovedTo φ ψ g) (a : Q.I₁ ⊕ Q.I₁) :
    (momentFactor k Q d a).map ψ = (g (Q.doubledSource a)).1 * (momentFactor k Q d a).map φ *
      (g (Q.doubledSource a))⁻¹.1 := by
  have key : ∀ {m n : ℕ} (X : Matrix (Fin m) (Fin n) (FramedLocusRing k Q d))
      (Y : Matrix (Fin n) (Fin m) (FramedLocusRing k Q d))
      (u : Matrix.GeneralLinearGroup (Fin m) B) (w : Matrix.GeneralLinearGroup (Fin n) B),
      X.map ψ = u.1 * X.map φ * w⁻¹.1 → Y.map ψ = w.1 * Y.map φ * u⁻¹.1 →
      (1 + X * Y).map ψ = u.1 * (1 + X * Y).map φ * u⁻¹.1 := fun X Y u w hX hY => by
    rw [Matrix.map_add _ (map_add ψ), Matrix.map_add _ (map_add φ), Matrix.map_mul (f := ψ),
      Matrix.map_mul (f := φ), Matrix.map_one _ (map_zero ψ) (map_one ψ),
      Matrix.map_one _ (map_zero φ) (map_one φ), hX, hY]
    have hw : w⁻¹.1 * w.1 = 1 := w.inv_mul
    have hu : u.1 * u⁻¹.1 = 1 := u.mul_inv
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hu, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc w⁻¹.1 w.1, hw, Matrix.one_mul]
  rcases a with e | e
  · exact key (forth k Q d e) (back k Q d e) (g (Q.s e)) (g (Q.t e)) (h (.inl e)) (h (.inr e))
  · have hu := (isUnit_composites (k := k) (Q := Q) (d := d) e).2
    have e₁ : ∀ χ : FramedLocusRing k Q d →ₐ[k] B, (momentFactor k Q d (.inr e)).map χ =
        ((1 + back k Q d e * forth k Q d e).map χ)⁻¹ := fun χ =>
      QuiverFrobenius.map_nonsing_inv χ.toRingHom hu
    have conj : ∀ {n : ℕ} (u : Matrix.GeneralLinearGroup (Fin n) B) (M : Matrix (Fin n) (Fin n) B),
        (u.1 * M * u⁻¹.1)⁻¹ = u.1 * M⁻¹ * u⁻¹.1 := fun u M => by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.coe_units_inv, ← Matrix.coe_units_inv,
        inv_inv, Matrix.mul_assoc]
    exact (e₁ ψ).trans (((congrArg Inv.inv (key (back k Q d e) (forth k Q d e) (g (Q.t e))
      (g (Q.s e)) (h (.inr e)) (h (.inl e)))).trans (conj _ _)).trans
        (congrArg (fun M => (g (Q.t e)).1 * M * (g (Q.t e))⁻¹.1) (e₁ φ).symm))

variable [DecidableEq Q.I₀] [LinearOrder Q.I₁]

/-- **The moment map is equivariant**: a change of basis conjugates its values. -/
theorem momentMap_equivariant (h : IsMovedTo φ ψ g) (v : Q.I₀) :
    (FramedLocusRing.momentMap k Q d v).map ψ =
      (g v).1 * (FramedLocusRing.momentMap k Q d v).map φ * (g v)⁻¹.1 := by
  have hg : (g v)⁻¹.1 * (g v).1 = 1 := (g v).inv_mul
  have key : ∀ l : List (Matrix (Fin (d v)) (Fin (d v)) (FramedLocusRing k Q d)),
      (∀ M ∈ l, M.map ψ = (g v).1 * M.map φ * (g v)⁻¹.1) →
      l.prod.map ψ = (g v).1 * l.prod.map φ * (g v)⁻¹.1 := fun l hl => by
    induction l with
    | nil => simp
    | cons M l ih =>
      rw [List.prod_cons, Matrix.map_mul (f := ψ), Matrix.map_mul (f := φ),
        hl M List.mem_cons_self, ih fun M hM => hl M (List.mem_cons_of_mem _ hM)]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (g v)⁻¹.1 (g v).1, hg, Matrix.one_mul]
  refine key _ fun M hM => ?_
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hM
  split_ifs with ha
  · subst ha
    exact map_momentFactor h a
  · simp

end Equivariance

section Fibre

variable {k : Type*} [CommRing k] {Q : SourceTargetQuiver} [Fintype Q.I₁] {d : Q.I₀ → ℕ}
  [DecidableEq Q.I₀] [LinearOrder Q.I₁] (g : Q.I₀ → k)

/-- The points of the fibre over `g`, with values in any algebra, are those at which the moment map
has the scalar values `g`. -/
theorem fibre_points {B : Type*} [CommRing B] [Algebra k B] (x : FramedLocusRing k Q d →ₐ[k] B) :
    (∀ z ∈ FramedLocusRing.fibreIdeal k Q d g, x z = 0) ↔
      ∀ v, (FramedLocusRing.momentMap k Q d v).map x =
        Matrix.diagonal fun _ => algebraMap k B (g v) := by
  have e : ∀ v i j, x ((FramedLocusRing.momentMap k Q d v -
      g v • (1 : Matrix (Fin (d v)) (Fin (d v)) (FramedLocusRing k Q d))) i j) =
      (FramedLocusRing.momentMap k Q d v).map x i j -
        (Matrix.diagonal fun _ => algebraMap k B (g v)) i j := fun v i j => by
    rw [Matrix.sub_apply, map_sub, Matrix.map_apply, Matrix.smul_apply, map_smul, Matrix.one_apply,
      Matrix.diagonal_apply, Algebra.algebraMap_eq_smul_one]
    split_ifs <;> simp
  constructor
  · exact fun h v => Matrix.ext fun i j =>
      sub_eq_zero.1 ((e v i j).symm.trans (h _ (Ideal.subset_span ⟨v, i, j, rfl⟩)))
  · intro h z hz
    refine (Ideal.span_le (I := RingHom.ker x)).2 ?_ hz
    rintro _ ⟨v, i, j, rfl⟩
    exact (e v i j).trans (by rw [h, sub_self])

/-- The zero representation lies in the fibre over one, which is so never empty. -/
theorem zero_mem_fibre :
    ∃ x : FramedLocusRing k Q d →ₐ[k] k, (∀ a i j, x (FramedLocusRing.gen k Q d a i j) = 0) ∧
      ∀ z ∈ FramedLocusRing.fibreIdeal k Q d 1, x z = 0 := by
  obtain ⟨x, hx, -⟩ := (FramedLocusSanity.locus_universal (k := k) (B := k)
    (0 : Q.MatrixFamily d k)).1 fun e => by
      rw [show FramedLocusSanity.startProduct (0 : Q.MatrixFamily d k) e = 0 from Matrix.zero_mul _,
        add_zero, Matrix.det_one]
      exact isUnit_one
  refine ⟨x, hx, (fibre_points 1 x).2 fun v => ?_⟩
  have hf : ∀ e, (forth k Q d e).map x = 0 := fun e => Matrix.ext fun i j => hx (.inl e) i j
  have hb : ∀ e, (back k Q d e).map x = 0 := fun e => Matrix.ext fun i j => hx (.inr e) i j
  have one : ∀ {m n : ℕ} (X : Matrix (Fin m) (Fin n) (FramedLocusRing k Q d))
      (Y : Matrix (Fin n) (Fin m) (FramedLocusRing k Q d)), X.map x = 0 →
      (1 + X * Y).map x = 1 := fun X Y hX => by
    rw [Matrix.map_add _ (map_add x), Matrix.map_mul (f := x), hX, Matrix.zero_mul, add_zero,
      Matrix.map_one _ (map_zero x) (map_one x)]
  have ha : ∀ a, (momentFactor k Q d a).map x = 1 := by
    rintro (e | e)
    · exact one _ _ (hf e)
    · refine (QuiverFrobenius.map_nonsing_inv x.toRingHom (isUnit_composites e).2).trans ?_
      exact (congrArg Inv.inv (one _ (forth k Q d e) (hb e))).trans inv_one
  have key : ∀ l : List (Matrix (Fin (d v)) (Fin (d v)) (FramedLocusRing k Q d)),
      (∀ M ∈ l, M.map x = 1) → l.prod.map x = 1 := fun l hl => by
    induction l with
    | nil => simp
    | cons M l ih =>
      rw [List.prod_cons, Matrix.map_mul (f := x), hl M List.mem_cons_self,
        ih fun M hM => hl M (List.mem_cons_of_mem _ hM), Matrix.one_mul]
  have h1 : (Matrix.diagonal fun _ => algebraMap k k ((1 : Q.I₀ → k) v)) =
      (1 : Matrix (Fin (d v)) (Fin (d v)) k) := by simp
  rw [h1]
  refine key _ fun M hM => ?_
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hM
  split_ifs with h
  · subst h
    exact ha a
  · simp

/-- Over scalars with `∏ g_v ^ d_v ≠ 1` the fibre is empty. -/
theorem fibre_empty [Fintype Q.I₀] (hg : IsUnit (∏ v, g v ^ d v - 1)) :
    FramedLocusRing.fibreIdeal k Q d g = ⊤ := by
  let I := FramedLocusRing.fibreIdeal k Q d g
  let x := Ideal.Quotient.mkₐ k I
  have h := (fibre_points g x).1 fun z hz => Ideal.Quotient.eq_zero_iff_mem.2 hz
  have e := congrArg x (prod_det_momentMap (k := k) (Q := Q) (d := d))
  rw [map_prod, map_one] at e
  have e' : ∀ v, x (FramedLocusRing.momentMap k Q d v).det = algebraMap k _ (g v ^ d v) :=
    fun v => by
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply, h, Matrix.det_diagonal]
    simp
  rw [Finset.prod_congr rfl fun v _ => e' v, ← map_prod] at e
  have h0 : algebraMap k (FramedLocusRing k Q d ⧸ I) (∏ v, g v ^ d v - 1) = 0 := by
    rw [map_sub, e, map_one, sub_self]
  exact Ideal.Quotient.subsingleton_iff.1
    (subsingleton_of_zero_eq_one (isUnit_zero_iff.1 (h0 ▸ hg.map (algebraMap k _))))

/-- For an arrow between lines the fibre over one has the equation `x x' = 0`. -/
theorem fibre_arrow :
    FramedLocusRing.fibreIdeal k oneArrow (fun _ => 1) 1 =
      Ideal.span {forth k oneArrow (fun _ => 1) 0 0 0 * back k oneArrow (fun _ => 1) 0 0 0} := by
  let x : FramedLocusRing k oneArrow fun _ => 1 := forth k oneArrow (fun _ => 1) 0 0 0
  let y : FramedLocusRing k oneArrow fun _ => 1 := back k oneArrow (fun _ => 1) 0 0 0
  let μ : Fin 2 → FramedLocusRing k oneArrow fun _ => 1 := fun v =>
    FramedLocusRing.momentMap k oneArrow (fun _ => 1) v 0 0
  obtain ⟨h0, h1⟩ := momentMap_arrow (k := k) fun _ => 1
  have e0 : μ 0 = 1 + y * x := by
    have := congrFun (congrFun h0 (0 : Fin 1)) (0 : Fin 1)
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply,
      Fin.sum_univ_one] at this
    exact this
  have e1 : μ 1 * (1 + x * y) = 1 := by
    have := congrFun (congrFun h1 (0 : Fin 1)) (0 : Fin 1)
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply,
      Fin.sum_univ_one] at this
    exact this
  have hμ : ∀ (v : Fin 2) (i j : Fin 1), (FramedLocusRing.momentMap k oneArrow (fun _ => 1) v -
      (1 : Fin 2 → k) v • 1 : Matrix (Fin 1) (Fin 1) (FramedLocusRing k oneArrow fun _ => 1)) i j =
        μ v - 1 := fun v i j => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [Pi.one_apply, one_smul]
    rfl
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ ⟨v, i, j, rfl⟩
    refine (Ideal.mem_span_singleton (y := x * y)).2 (Dvd.dvd.trans ?_ (hμ v i j).symm.dvd)
    revert v
    refine Fin.forall_fin_two.2 ⟨fun _ _ => ⟨1, ?_⟩, fun _ _ => ⟨-μ 1, ?_⟩⟩
    · linear_combination e0
    · linear_combination e1
  · rintro _ rfl
    refine Ideal.subset_span ⟨(0 : Fin 2), (0 : Fin 1), (0 : Fin 1), (Eq.trans ?_ (hμ 0 0 0).symm)⟩
    linear_combination -e0

/-- For a loop the points of the fibre over one are the commuting pairs of matrices. -/
theorem fibre_loop (N : ℕ) (x : FramedLocusRing k oneLoop (fun _ => N) →ₐ[k] k) :
    (∀ z ∈ FramedLocusRing.fibreIdeal k oneLoop (fun _ => N) 1, x z = 0) ↔
      Commute ((forth k oneLoop (fun _ => N) 0).map x : Matrix (Fin N) (Fin N) k)
        ((back k oneLoop (fun _ => N) 0).map x) := by
  let A : Matrix (Fin N) (Fin N) k := (forth k oneLoop (fun _ => N) 0).map x
  let B : Matrix (Fin N) (Fin N) k := (back k oneLoop (fun _ => N) 0).map x
  let M : Matrix (Fin N) (Fin N) k := (FramedLocusRing.momentMap k oneLoop (fun _ => N) 0).map x
  have one : ∀ X Y : Matrix (Fin N) (Fin N) (FramedLocusRing k oneLoop fun _ => N),
      (1 + X * Y).map x = 1 + X.map x * Y.map x := fun X Y => by
    rw [Matrix.map_add _ (map_add x), Matrix.map_mul (f := x),
      Matrix.map_one _ (map_zero x) (map_one x)]
  have h : (1 + B * A) * M = 1 + A * B := by
    have := congrArg (fun Z => Z.map x) (momentMap_loop (k := k) N)
    simp only [Matrix.map_mul (f := x)] at this
    exact (congrArg (· * M) (one _ _).symm).trans (this.trans (one _ _))
  have hu : IsUnit (1 + B * A) := by
    have := (isUnit_composites (k := k) (Q := oneLoop) (d := fun _ => N) 0).2.map x
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply] at this
    exact (Matrix.isUnit_iff_isUnit_det _).2 ((congrArg (fun Z => IsUnit Z.det) (one _ _)).mp this)
  have hM : (∀ z ∈ FramedLocusRing.fibreIdeal k oneLoop (fun _ => N) 1, x z = 0) ↔ M = 1 := by
    refine (fibre_points (Q := oneLoop) (d := fun _ => N) 1 x).trans
      ⟨fun h => (h (0 : Fin 1)).trans (by simp), fun h v => ?_⟩
    obtain rfl : v = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ v 0
    exact h.trans (by simp)
  rw [hM]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [e, mul_one] at h
    exact (add_left_cancel h).symm
  · have e' : A * B = B * A := e
    exact hu.mul_left_cancel (by rw [h, e', mul_one])

end Fibre

section Action

open QuiverFrobenius ReductiveDatum FurtherNotions

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₁] {d : Q.I₀ → ℕ}

/-- The action is the natural one. -/
theorem action_natural :
    IsNaturalAction (FramedLocusRing.gen ℂ Q d) (FramedLocusRing.action Q d) :=
  isNaturalAction_locusAction

/-- For an arrow between lines `h_μ` scales the coordinate `x` by `μ(ε)` at the start of the arrow
and by `-μ(ε)` at its end, and that of the reversed arrow the other way round. -/
theorem action_weight (μ : (Fin 1 → ℤ) →+ ℤ) :
    let x := FramedLocusRing.gen ℂ oneArrow (fun _ => 1) (.inl 0) 0 0
    let y := FramedLocusRing.gen ℂ oneArrow (fun _ => 1) (.inr 0) 0 0
    let h := fun v : Fin 2 => ((FramedLocusRing.action oneArrow fun _ => 1).atVertex v).act
      (envelopingAlgebra.ι _ ℂ (lieAlgebra.h (gl 1) ℂ μ))
    (h 0 x = (μ 1 : ℂ) • x ∧ h 1 x = (-μ 1 : ℂ) • x) ∧
      h 0 y = (-μ 1 : ℂ) • y ∧ h 1 y = (μ 1 : ℂ) • y := by
  have hσ := action_natural (Q := oneArrow) (d := fun _ => 1)
  have h1 : (Pi.single (0 : Fin 1) (1 : ℤ) : Fin 1 → ℤ) = 1 := by
    funext i; fin_cases i; simp
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simpa [vertexWeight, h1] using hσ.act_h 0 (.inl 0) 0 0 μ
  · simpa [vertexWeight, h1] using hσ.act_h 1 (.inl 0) 0 0 μ
  · simpa [vertexWeight, h1] using hσ.act_h 0 (.inr 0) 0 0 μ
  · simpa [vertexWeight, h1] using hσ.act_h 1 (.inr 0) 0 0 μ

/-- The representation of the double of `Q` at a point of `M_fr(Q, d)°`. -/
def pointRep (x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ) : Q.MatrixFamily d ℂ :=
  fun a => (FramedLocusRing.gen ℂ Q d a).map x

omit [DecidableEq Q.I₀] in
/-- `GL_d` acts on the points of `M_fr(Q, d)°` by change of basis. -/
theorem exists_pointRep_eq (g : ∀ v, Matrix.GeneralLinearGroup (Fin (d v)) ℂ)
    (x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ) :
    ∃ y : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ, pointRep y = changeOfBasis g (pointRep x) := by
  have hx := (FramedLocusSanity.locus_points (K := ℂ) (pointRep x)).1 ⟨x, fun _ _ _ => rfl⟩
  have key : ∀ {m n : ℕ} (u : Matrix.GeneralLinearGroup (Fin m) ℂ)
      (w : Matrix.GeneralLinearGroup (Fin n) ℂ) (X : Matrix (Fin m) (Fin n) ℂ)
      (Y : Matrix (Fin n) (Fin m) ℂ),
      (1 + (w.1 * Xᵀ * u⁻¹.1)ᵀ * (u.1 * Yᵀ * w⁻¹.1)ᵀ).det = (1 + X * Y).det := fun u w X Y => by
    have hw : w⁻¹.1 * w.1 = 1 := w.inv_mul
    have hu : u.1 * u⁻¹.1 = 1 := u.mul_inv
    have hw' : w.1ᵀ * w⁻¹.1ᵀ = 1 := by rw [← Matrix.transpose_mul, hw, Matrix.transpose_one]
    have hu' : u⁻¹.1ᵀ * u.1ᵀ = 1 := by rw [← Matrix.transpose_mul, hu, Matrix.transpose_one]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc w.1ᵀ, hw', Matrix.one_mul, Matrix.det_one_add_mul_comm,
      Matrix.mul_assoc, Matrix.mul_assoc, mul_eq_one_comm.1 hu', Matrix.mul_one]
  obtain ⟨y, hy⟩ := (FramedLocusSanity.locus_points (K := ℂ) (changeOfBasis g (pointRep x))).2
    fun e => (key _ _ _ _).trans_ne (hx e)
  exact ⟨y, funext fun a => Matrix.ext fun i j => hy a i j⟩

omit [DecidableEq Q.I₀] in
/-- The value of a polynomial at a point. -/
theorem point_toLocus (x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ) (f : QuiverCoordinateRing ℂ Q d) :
    x (toLocus f) = value (pointRep x) f := by
  have h : (x.comp toLocus : MvPolynomial (Q.Entry d) ℂ →ₐ[ℂ] ℂ) = value (pointRep x) :=
    MvPolynomial.algHom_ext fun e => (value_gen (pointRep x) e.1 e.2.1 e.2.2).symm
  exact DFunLike.congr_fun h f

omit [DecidableEq Q.I₀] in
/-- A function on `M_fr(Q, d)°` is a quotient of polynomials, the second without zeros there. -/
theorem exists_quotient (z : FramedLocusRing ℂ Q d) :
    ∃ f s : QuiverCoordinateRing ℂ Q d, z * toLocus s = toLocus f ∧
      ∀ x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ, x (toLocus s) ≠ 0 := by
  obtain ⟨⟨f, s⟩, h⟩ := IsLocalization.surj (M := Submonoid.powers (locusDeterminant ℂ Q d))
    (S := Localization.Away (locusDeterminant ℂ Q d)) z
  exact ⟨f, s.1, h, fun x => ((IsLocalization.map_units
    (Localization.Away (locusDeterminant ℂ Q d)) s).map x).ne_zero⟩

/-- The derivative of a function along the curve of the points `exp (-t B) • x`. -/
theorem hasDerivAt_point (w : Q.I₀) (u : (gl (d w)).lieAlgebra ℂ)
    (x : ℂ → FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ)
    (hx : ∀ t, pointRep (x t) = changeOfBasis
      (Function.update 1 w (expGL (t • lieVectorRep (d w) u)))⁻¹ (pointRep (x 0)))
    (z : FramedLocusRing ℂ Q d) :
    HasDerivAt (fun t => x t z) (x 0 (((FramedLocusRing.action Q d).atVertex w).act
      (envelopingAlgebra.ι _ ℂ u) z)) 0 := by
  let B := actingFamily w (lieVectorRep (d w) u)
  have hx' : ∀ t, pointRep (x t) = changeOfBasis (fun v => expGL (t • B v))⁻¹ (pointRep (x 0)) :=
    fun t => by rw [hx t, ActionSanity.update_expGL]
  let D := ((FramedLocusRing.action Q d).atVertex w).act (envelopingAlgebra.ι _ ℂ u)
  have hD : ∀ f : QuiverCoordinateRing ℂ Q d,
      HasDerivAt (fun t => x t (toLocus f)) (x 0 (D (toLocus f))) 0 := by
    intro f
    have h1 := hasDerivAt_value B (pointRep (x 0)) f
    simp only [← hx', ← point_toLocus] at h1
    refine h1.congr_deriv ((point_toLocus (x 0) _).symm.trans (congrArg (x 0) ?_))
    refine Eq.trans ?_ (locusAction_toLocus w _ f).symm
    exact congrArg toLocus (derivationAct_ι (A := MvPolynomial (Q.Entry d) ℂ) _
      (naturalDerivation w) u f).symm
  obtain ⟨f, s, h, hs⟩ := exists_quotient z
  have h1 : (fun t => x t z) = fun t => x t (toLocus f) / x t (toLocus s) := by
    funext t
    rw [eq_div_iff (hs _), ← map_mul, h]
  have h2 : D z * toLocus s + z * D (toLocus s) = D (toLocus f) := by
    rw [← h]
    exact (ActionSanity.act_ι_mul _ w u z (toLocus s)).symm
  rw [h1]
  refine ((hD f).div (hD s) (hs _)).congr_deriv ?_
  rw [div_eq_iff (pow_ne_zero 2 (hs _)), ← h2, ← h]
  simp only [map_add, map_mul]
  ring

/-- **The action is the derivative of the action of the group.** Let `B` be the matrix of an element
`u` of `𝔤𝔩_(d w)`.  The element `exp (-t B)` of `GL_(d w)` takes a point `x₀` of `M_fr(Q, d)°` to a
point `x t`, and for every function `z` on `M_fr(Q, d)°` the derivative of `z (x t)` at `t = 0` is
the value of `u · z` at `x₀`. -/
theorem action_derivative (w : Q.I₀) (u : (gl (d w)).lieAlgebra ℂ)
    (x₀ : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ) :
    ∃ x : ℂ → FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ,
      (∀ t, pointRep (x t) = changeOfBasis
        (Function.update 1 w (expGL (t • lieVectorRep (d w) u)))⁻¹ (pointRep x₀)) ∧
      ∀ z, HasDerivAt (fun t => x t z) (x₀ (((FramedLocusRing.action Q d).atVertex w).act
        (envelopingAlgebra.ι _ ℂ u) z)) 0 := by
  choose x hx using fun t : ℂ => exists_pointRep_eq
    (Function.update 1 w (expGL (t • lieVectorRep (d w) u)))⁻¹ x₀
  have h0 : x 0 = x₀ := by
    have h := hx 0
    have h1 : Function.update (1 : ∀ v, Matrix.GeneralLinearGroup (Fin (d v)) ℂ) w 1 = 1 :=
      Function.update_eq_self w 1
    rw [zero_smul, expGL_zero, h1, inv_one, changeOfBasis_one] at h
    refine ((FramedLocusSanity.locus_universal (pointRep x₀)).1 fun e => ?_).unique
      (fun a i j => congrFun (congrFun (congrFun h a) i) j) fun _ _ _ => rfl
    exact isUnit_iff_ne_zero.2
      ((FramedLocusSanity.locus_points (K := ℂ) (pointRep x₀)).1 ⟨x₀, fun _ _ _ => rfl⟩ e)
  subst h0
  exact ⟨x, hx, hasDerivAt_point w u x hx⟩

end Action

section Stability

/-- A subspace of a line is zero or everything. -/
theorem line_subspace (U : Submodule ℂ (Fin 1 → ℂ)) : U = ⊥ ∨ U = ⊤ := by
  have h := Submodule.finrank_le U
  rw [Module.finrank_fin_fun] at h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h
  · exact Or.inl (Submodule.finrank_eq_zero.1 h)
  · exact Or.inr (Submodule.eq_top_of_finrank_eq (by rw [h, Module.finrank_fin_fun]))

/-- For `θ = (1, -1)` an arrow between lines is stable exactly when it is not zero. -/
theorem arrow_stable_iff (x : FramedLocusRing ℂ oneArrow (fun _ => 1) →ₐ[ℂ] ℂ) :
    FramedLocusRing.IsStablePoint (![1, -1] : Fin 2 → ℤ) x ↔
      x (FramedLocusRing.gen ℂ oneArrow (fun _ => 1) (.inl 0) 0 0) ≠ 0 := by
  constructor
  · rintro ⟨-, -, h⟩ h0
    have h' := h (fun v => if v = (0 : Fin 2) then ⊤ else ⊥) ?_ ⟨(0 : Fin 2), by simp⟩
      ⟨(1 : Fin 2), by simp⟩
    · simp [Fin.sum_univ_two] at h'
    · rintro (a | a) u hu <;> obtain rfl : a = (0 : Fin 1) := Subsingleton.elim _ _
      · simp only [Sum.elim_inl, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte,
          Submodule.mem_bot]
        funext j
        obtain rfl : j = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ j 0
        simp [Matrix.vecMul, dotProduct, h0]
      · simp
  · intro h0
    refine ⟨by simp [Fin.sum_univ_two], ⟨(0 : Fin 2), one_ne_zero⟩, fun U hU hb ht => ?_⟩
    have hx : U (0 : Fin 2) = ⊤ → U (1 : Fin 2) = ⊤ := fun hs => by
      rcases line_subspace (U (1 : Fin 2)) with h1 | h1
      · exfalso
        have h2 := hU (.inl (0 : Fin 1)) (fun _ => 1) (by simp [hs])
        simp only [Sum.elim_inl] at h2
        rw [h1, Submodule.mem_bot] at h2
        have h3 := congrFun h2 (0 : Fin 1)
        simp [Matrix.vecMul, dotProduct, h0] at h3
      · exact h1
    rcases line_subspace (U (0 : Fin 2)) with h | h <;>
      rcases line_subspace (U (1 : Fin 2)) with h' | h'
    · obtain ⟨v, hv⟩ := hb
      fin_cases v
      · exact absurd h hv
      · exact absurd h' hv
    · have e0 : Module.finrank ℂ (U (0 : Fin 2)) = 0 := Submodule.finrank_eq_zero.2 h
      have e1 : Module.finrank ℂ (U (1 : Fin 2)) = 1 := by
        rw [h', finrank_top, Module.finrank_fin_fun]
      simp [Fin.sum_univ_two, e0, e1]
    · exact absurd ((hx h).symm.trans h') top_ne_bot
    · obtain ⟨v, hv⟩ := ht
      fin_cases v
      · exact absurd h hv
      · exact absurd h' hv

/-- For `θ = (-1, 1)` an arrow between lines is stable only when its reverse is not zero. -/
theorem arrow_opposite (x : FramedLocusRing ℂ oneArrow (fun _ => 1) →ₐ[ℂ] ℂ) :
    FramedLocusRing.IsStablePoint (![-1, 1] : Fin 2 → ℤ) x →
      x (FramedLocusRing.gen ℂ oneArrow (fun _ => 1) (.inr 0) 0 0) ≠ 0 := by
  rintro ⟨-, -, h⟩ h0
  have h' := h (fun v => if v = (1 : Fin 2) then ⊤ else ⊥) ?_ ⟨(1 : Fin 2), by simp⟩
    ⟨(0 : Fin 2), by simp⟩
  · simp [Fin.sum_univ_two] at h'
  · rintro (a | a) u hu <;> obtain rfl : a = (0 : Fin 1) := Subsingleton.elim _ _
    · simp
    · simp only [Sum.elim_inr, zero_ne_one, ↓reduceIte, Submodule.mem_bot]
      funext j
      obtain rfl : j = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ j 0
      simp [Matrix.vecMul, dotProduct, h0]

/-- For `θ = (-1, 1)` an arrow between lines whose reverse is not zero is stable: the
subrepresentations are those of the doubled quiver. -/
theorem arrow_opposite_stable (x : FramedLocusRing ℂ oneArrow (fun _ => 1) →ₐ[ℂ] ℂ)
    (h0 : x (FramedLocusRing.gen ℂ oneArrow (fun _ => 1) (.inr 0) 0 0) ≠ 0) :
    FramedLocusRing.IsStablePoint (![-1, 1] : Fin 2 → ℤ) x := by
  refine ⟨by simp [Fin.sum_univ_two], ⟨(0 : Fin 2), one_ne_zero⟩, fun U hU hb ht => ?_⟩
  have hx : U (1 : Fin 2) = ⊤ → U (0 : Fin 2) = ⊤ := fun hs => by
    rcases line_subspace (U (0 : Fin 2)) with h1 | h1
    · exfalso
      have h2 := hU (.inr (0 : Fin 1)) (fun _ => 1) (by simp [hs])
      simp only [Sum.elim_inr] at h2
      rw [h1, Submodule.mem_bot] at h2
      have h3 := congrFun h2 (0 : Fin 1)
      simp [Matrix.vecMul, dotProduct, h0] at h3
    · exact h1
  rcases line_subspace (U (0 : Fin 2)) with h | h <;>
    rcases line_subspace (U (1 : Fin 2)) with h' | h'
  · obtain ⟨v, hv⟩ := hb
    fin_cases v
    · exact absurd h hv
    · exact absurd h' hv
  · exact absurd ((hx h').symm.trans h) top_ne_bot
  · have e0 : Module.finrank ℂ (U (1 : Fin 2)) = 0 := Submodule.finrank_eq_zero.2 h'
    have e1 : Module.finrank ℂ (U (0 : Fin 2)) = 1 := by
      rw [h, finrank_top, Module.finrank_fin_fun]
    simp [Fin.sum_univ_two, e0, e1]
  · obtain ⟨v, hv⟩ := ht
    fin_cases v
    · exact absurd h hv
    · exact absurd h' hv

/-- The points of an arrow between lines: `1 + a b ≠ 0`. -/
theorem exists_arrow_point (a b : ℂ) (h : 1 + a * b ≠ 0) :
    ∃ x : FramedLocusRing ℂ oneArrow (fun _ => 1) →ₐ[ℂ] ℂ,
      x (FramedLocusRing.gen ℂ oneArrow (fun _ => 1) (.inl 0) 0 0) = a ∧
        x (FramedLocusRing.gen ℂ oneArrow (fun _ => 1) (.inr 0) 0 0) = b := by
  let G : oneArrow.MatrixFamily (fun _ => 1) ℂ := fun x =>
    Matrix.of fun _ _ => Sum.elim (fun _ => a) (fun _ => b) x
  obtain ⟨x, hx⟩ := (FramedLocusSanity.locus_points (K := ℂ) G).2 fun e => by
    simpa [G, FramedLocusSanity.startProduct, Matrix.mul_apply] using h
  exact ⟨x, hx (.inl 0) 0 0, hx (.inr 0) 0 0⟩

/-- There are stable points for `θ = (-1, 1)`: reverse arrow one, arrow zero. -/
theorem exists_stable_opposite :
    ∃ x : FramedLocusRing ℂ oneArrow (fun _ => 1) →ₐ[ℂ] ℂ,
      FramedLocusRing.IsStablePoint (![-1, 1] : Fin 2 → ℤ) x := by
  obtain ⟨x, -, hb⟩ := exists_arrow_point 0 1 (by simp)
  exact ⟨x, arrow_opposite_stable x (by simp [hb])⟩

/-- A loop on a line is stable at `θ = 0`, and at no other `θ`. -/
theorem loop_stable_iff (θ : Fin 1 → ℤ)
    (x : FramedLocusRing ℂ oneLoop (fun _ => 1) →ₐ[ℂ] ℂ) :
    FramedLocusRing.IsStablePoint θ x ↔ θ 0 = 0 := by
  constructor
  · rintro ⟨h, -, -⟩
    simpa using h
  · intro h
    refine ⟨by simp [h], ⟨(0 : Fin 1), one_ne_zero⟩, fun U _ hb ht => ?_⟩
    obtain ⟨v, hv⟩ := hb
    obtain ⟨w, hw⟩ := ht
    obtain rfl : v = w := @Subsingleton.elim (Fin 1) _ v w
    rcases line_subspace (U v) with h | h
    · exact absurd h hv
    · exact absurd h hw

/-- The zero-dimensional representation is not stable. -/
theorem zero_not_stable (x : FramedLocusRing ℂ oneLoop (fun _ => 0) →ₐ[ℂ] ℂ) :
    ¬ FramedLocusRing.IsStablePoint (0 : Fin 1 → ℤ) x := by
  rintro ⟨-, ⟨v, hv⟩, -⟩
  exact hv rfl

/-- For `θ = 0` stable means simple: a loop on a plane given by an exchange and a diagonal matrix
with two eigenvalues is stable, two diagonal matrices are not. -/
theorem loop_plane_stable (x : FramedLocusRing ℂ oneLoop (fun _ => 2) →ₐ[ℂ] ℂ)
    (hD : (FramedLocusRing.gen ℂ oneLoop (fun _ => 2) (.inr 0)).map x =
      (Matrix.diagonal ![(1 : ℂ), 2] : Matrix (Fin 2) (Fin 2) ℂ)) :
    ((FramedLocusRing.gen ℂ oneLoop (fun _ => 2) (.inl 0)).map x =
        (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) →
      FramedLocusRing.IsStablePoint (0 : Fin 1 → ℤ) x) ∧
    ((FramedLocusRing.gen ℂ oneLoop (fun _ => 2) (.inl 0)).map x =
        (Matrix.diagonal ![(3 : ℂ), 4] : Matrix (Fin 2) (Fin 2) ℂ) →
      ¬ FramedLocusRing.IsStablePoint (0 : Fin 1 → ℤ) x) := by
  refine ⟨fun hA => ⟨by simp, ⟨(0 : Fin 1), two_ne_zero⟩, fun U hU hb ht => ?_⟩,
    fun hA hs => ?_⟩
  · obtain ⟨v, hv⟩ := hb
    obtain rfl : v = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ v 0
    obtain ⟨w, hw⟩ := ht
    obtain rfl : w = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ w 0
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 hv
    have hswap : ∀ w ∈ U (0 : Fin 1), (![w 1, w 0] : Fin 2 → ℂ) ∈ U (0 : Fin 1) := fun w hw => by
      have h : _ ∈ U (0 : Fin 1) := hU (.inl 0) w hw
      rw [hA] at h
      convert h using 1
      funext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    have hsc : ∀ w ∈ U (0 : Fin 1), (![w 0, 2 * w 1] : Fin 2 → ℂ) ∈ U (0 : Fin 1) :=
        fun w hw => by
      have h : _ ∈ U (0 : Fin 1) := hU (.inr 0) w hw
      rw [hD] at h
      convert h using 1
      funext j; fin_cases j <;> simp [Matrix.vecMul_diagonal, mul_comm]
    have h2 : ∀ w ∈ U (0 : Fin 1), (![0, w 1] : Fin 2 → ℂ) ∈ U (0 : Fin 1) ∧
        (![w 0, 0] : Fin 2 → ℂ) ∈ U (0 : Fin 1) := fun w hw => by
      refine ⟨?_, ?_⟩
      · convert sub_mem (hsc w hw) hw using 1
        funext j; fin_cases j <;> simp [two_mul]
      · convert sub_mem (add_mem hw hw) (hsc w hw) using 1
        funext j; fin_cases j <;> simp [two_mul]
    have he : ∀ i, ∃ c : ℂ, c ≠ 0 ∧ (![c, 0] : Fin 2 → ℂ) ∈ U (0 : Fin 1) ∨ u i = 0 := fun i => by
      by_cases hi : u i = 0
      · exact ⟨1, Or.inr hi⟩
      · refine ⟨u i, Or.inl ⟨hi, ?_⟩⟩
        fin_cases i
        · exact (h2 u hu).2
        · exact (h2 _ (hswap u hu)).2
    have h0 : (![1, 0] : Fin 2 → ℂ) ∈ U (0 : Fin 1) := by
      by_cases hi : u 0 = 0
      · obtain ⟨c, hc⟩ := he 1
        have h1 : u 1 ≠ 0 := fun h1 => hu0 (funext fun j => by fin_cases j <;> assumption)
        obtain ⟨hc0, hc⟩ := hc.resolve_right h1
        convert (U (0 : Fin 1)).smul_mem c⁻¹ hc using 1
        funext j; fin_cases j <;> simp [hc0]
      · obtain ⟨c, hc⟩ := he 0
        obtain ⟨hc0, hc⟩ := hc.resolve_right hi
        convert (U (0 : Fin 1)).smul_mem c⁻¹ hc using 1
        funext j; fin_cases j <;> simp [hc0]
    refine absurd (eq_top_iff.2 fun w _ => ?_) hw
    convert add_mem ((U (0 : Fin 1)).smul_mem (w 0) h0)
      ((U (0 : Fin 1)).smul_mem (w 1) (hswap _ h0)) using 1
    funext j; fin_cases j <;> simp
  · let e : Fin 2 → ℂ := ![1, 0]
    have h := hs.2.2 (fun _ => Submodule.span ℂ {e}) ?_
      ⟨(0 : Fin 1), Submodule.span_singleton_eq_bot.not.2 fun he =>
        one_ne_zero (congrFun he 0)⟩ ⟨(0 : Fin 1), fun ht => ?_⟩
    · simp at h
    · intro a u hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
      rw [Matrix.smul_vecMul]
      refine Submodule.smul_mem _ c ?_
      rcases a with a | a <;> obtain rfl : a = (0 : Fin 1) := Subsingleton.elim _ _
      · rw [hA]
        refine Submodule.mem_span_singleton.2 ⟨3, ?_⟩
        funext j; fin_cases j <;> simp [e, Matrix.vecMul_diagonal]
      · rw [hD]
        refine Submodule.mem_span_singleton.2 ⟨1, ?_⟩
        funext j; fin_cases j <;> simp [e, Matrix.vecMul_diagonal]
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
        (ht ▸ Submodule.mem_top : (![0, 1] : Fin 2 → ℂ) ∈ Submodule.span ℂ {e})
      simpa [e] using congrFun hc 1

/-- Both points exist, so for a loop on a plane and `θ = 0` some points are stable and some are
not. -/
theorem exists_loop_plane :
    (∃ x : FramedLocusRing ℂ oneLoop (fun _ => 2) →ₐ[ℂ] ℂ,
      FramedLocusRing.IsStablePoint (0 : Fin 1 → ℤ) x) ∧
    ∃ x : FramedLocusRing ℂ oneLoop (fun _ => 2) →ₐ[ℂ] ℂ,
      ¬ FramedLocusRing.IsStablePoint (0 : Fin 1 → ℤ) x := by
  have key : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, (1 + A * Matrix.diagonal ![1, 2]).det ≠ 0 →
      ∃ x : FramedLocusRing ℂ oneLoop (fun _ => 2) →ₐ[ℂ] ℂ,
        (FramedLocusRing.gen ℂ oneLoop (fun _ => 2) (.inl 0)).map x = A ∧
          (FramedLocusRing.gen ℂ oneLoop (fun _ => 2) (.inr 0)).map x =
            Matrix.diagonal ![1, 2] := by
    intro A hA
    let G : oneLoop.MatrixFamily (fun _ => 2) ℂ :=
      Sum.rec (fun _ => A) (fun _ => Matrix.diagonal ![1, 2])
    obtain ⟨x, hx⟩ := (FramedLocusSanity.locus_points (K := ℂ) G).2 fun _ => hA
    exact ⟨x, Matrix.ext fun i j => hx (.inl 0) i j, Matrix.ext fun i j => hx (.inr 0) i j⟩
  obtain ⟨x, hA, hD⟩ := key !![0, 1; 1, 0] (by
    simp [Matrix.det_fin_two, Matrix.vecMul_diagonal]; norm_num)
  obtain ⟨y, hA', hD'⟩ := key (Matrix.diagonal ![3, 4]) (by
    simp [Matrix.det_fin_two]; norm_num)
  exact ⟨⟨x, (loop_plane_stable x hD).1 hA⟩, y, (loop_plane_stable y hD').2 hA'⟩

/-- Two lines without arrows are not stable. -/
theorem sum_not_stable
    (x : FramedLocusRing ℂ ⟨Fin 2, PEmpty, PEmpty.elim, PEmpty.elim⟩ (fun _ => 1) →ₐ[ℂ] ℂ) :
    ¬ FramedLocusRing.IsStablePoint (0 : Fin 2 → ℤ) x := by
  rintro ⟨-, -, h⟩
  have h' := h (fun v => if v = (0 : Fin 2) then ⊤ else ⊥)
    (fun a => by rcases a with a | a <;> exact a.elim) ⟨(0 : Fin 2), by simp⟩
    ⟨(1 : Fin 2), by simp⟩
  simp at h'

/-- At `θ = 0` the stable points are the simple representations of the doubled quiver. -/
theorem stable_zero_iff {Q : SourceTargetQuiver} [Fintype Q.I₀] [Fintype Q.I₁]
    {d : Q.I₀ → ℕ} (x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ) :
    FramedLocusRing.IsStablePoint (0 : Q.I₀ → ℤ) x ↔ (∃ v, d v ≠ 0) ∧
      ∀ U : ∀ v, Submodule ℂ (Fin (d v) → ℂ),
        (∀ a, ∀ u ∈ U (Q.doubledSource a),
          Matrix.vecMul u ((FramedLocusRing.gen ℂ Q d a).map x) ∈ U (Q.doubledTarget a)) →
        (∀ v, U v = ⊥) ∨ ∀ v, U v = ⊤ := by
  constructor
  · rintro ⟨-, hd, h⟩
    refine ⟨hd, fun U hU => ?_⟩
    by_contra hc
    rw [not_or, not_forall, not_forall] at hc
    simpa using h U hU hc.1 hc.2
  · rintro ⟨hd, h⟩
    refine ⟨by simp, hd, fun U hU hb ht => ?_⟩
    rcases h U hU with h' | h'
    · exact absurd (h' hb.choose) hb.choose_spec
    · exact absurd (h' ht.choose) ht.choose_spec

open FurtherNotions in
/-- **Stability is invariant under `GL_d`.** -/
theorem stable_changeOfBasis {Q : SourceTargetQuiver.{0, 0}} [Fintype Q.I₀] [Fintype Q.I₁]
    {d : Q.I₀ → ℕ} (θ : Q.I₀ → ℤ) (g : ∀ v, Matrix.GeneralLinearGroup (Fin (d v)) ℂ)
    (x y : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ) (h : pointRep y = changeOfBasis g (pointRep x))
    (hx : FramedLocusRing.IsStablePoint θ x) : FramedLocusRing.IsStablePoint θ y := by
  obtain ⟨h0, hd, hU⟩ := hx
  refine ⟨h0, hd, fun U hy hb ht => ?_⟩
  let e : ∀ v, (Fin (d v) → ℂ) ≃ₗ[ℂ] (Fin (d v) → ℂ) := fun v =>
    Matrix.toLin'OfInv (g v).inv_mul (g v).mul_inv
  have he : ∀ v u, e v u = (g v).1 *ᵥ u := fun v u => rfl
  let U' : ∀ v, Submodule ℂ (Fin (d v) → ℂ) := fun v => (U v).map (e v).symm.toLinearMap
  have hmem : ∀ v u, u ∈ U' v ↔ e v u ∈ U v := fun v u => by
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm]
  have hr : ∀ v, Module.finrank ℂ (U' v) = Module.finrank ℂ (U v) := fun v =>
    LinearEquiv.finrank_map_eq (e v).symm (U v)
  simp only [← hr]
  refine hU U' (fun a u hu => ?_) (hb.imp fun v hv h' => hv ?_) (ht.imp fun v hv h' => hv ?_)
  · rw [hmem] at hu ⊢
    have h1 := hy a _ hu
    have h2 : (FramedLocusRing.gen ℂ Q d a).map y = _ := congrFun h a
    rw [h2] at h1
    have h3 : (g (Q.doubledSource a))⁻¹.1 * (g (Q.doubledSource a)).1 = 1 :=
      (g (Q.doubledSource a)).inv_mul
    rw [he, changeOfBasis, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, Matrix.mul_assoc, h3,
      Matrix.mul_one, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose] at h1
    exact h1
  · exact (Submodule.map_eq_bot_iff (e := (e v).symm)).1 h'
  · exact (Submodule.map_eq_top_iff (e := (e v).symm)).1 h'

end Stability

section Chart

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}

/-- **The functions on pairs of invertible matrices at the loops**, `FramedCoordinateRing`, are those
of `M_fr(Q, d)°` with an inverse of one function `δ`, and the action, the moment map and stability
there are the restrictions of those of `M_fr(Q, d)°`.  Without loops `δ` is one. -/
theorem exists_chart :
    ∃ (χ : FramedLocusRing ℂ Q d →ₐ[ℂ] FramedCoordinateRing ℂ Q d) (δ : FramedLocusRing ℂ Q d),
      Function.Injective χ ∧ IsUnit (χ δ) ∧ (∀ z, ∃ w n, χ δ ^ n * z = χ w) ∧
      ((∀ e, Q.s e ≠ Q.t e) → δ = 1) ∧
      (∀ v h z, χ (((FramedLocusRing.action Q d).atVertex v).act h z) =
        ((FramedCoordinateRing.action Q d).atVertex v).act h (χ z)) ∧
      (∀ v, (FramedLocusRing.momentMap ℂ Q d v).map χ = FramedCoordinateRing.momentMap ℂ Q d v) ∧
      ∀ (θ : Q.I₀ → ℤ) (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ),
        FramedCoordinateRing.IsStablePoint θ x ↔ FramedLocusRing.IsStablePoint θ (x.comp χ) := by
  obtain ⟨χ, h⟩ := ShortProofs.QuiverReduction.exists_isMomentChart (Q := Q) (d := d)
  refine ⟨χ, ShortProofs.QuiverReduction.loopDeterminant Q d, h.injective, h.isUnit, h.surj,
    fun hQ => ?_, h.equivariant, h.momentMap, h.stable⟩
  exact Finset.prod_eq_one fun e _ => dif_neg (hQ e)

end Chart

end QuantumGroup.HamiltonianLocusSanity

namespace Supplements.HamiltonianLocusSanity

open QuantumGroup HamiltonianLocusSanity SourceTargetQuiver Matrix QuiverFrobenius ReductiveDatum

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₁] {d : Q.I₀ → ℕ}

/-- The matrix, with constant functions as entries, by which an element of `𝔤𝔩_(d w)` acts on the
space at the vertex `r`. -/
def matrixAt (w r : Q.I₀) (u : (gl (d w)).lieAlgebra ℂ) :
    Matrix (Fin (d r)) (Fin (d r)) (FramedLocusRing ℂ Q d) :=
  (vertexMatrix w r (lieVectorRep (d w) u)).map (algebraMap ℂ _)

/-- An element `u` of `𝔤𝔩_(d w)` takes the matrix `X` of an arrow to `uᵀ X - X uᵀ`, with the terms
for the ends that are at `w`. -/
theorem action_gen (w : Q.I₀) (u : (gl (d w)).lieAlgebra ℂ) (a : Q.I₁ ⊕ Q.I₁) :
    (FramedLocusRing.gen ℂ Q d a).map (((FramedLocusRing.action Q d).atVertex w).act
      (envelopingAlgebra.ι _ ℂ u)) =
        (matrixAt w (Q.doubledSource a) u)ᵀ * FramedLocusRing.gen ℂ Q d a -
          FramedLocusRing.gen ℂ Q d a * (matrixAt w (Q.doubledTarget a) u)ᵀ := by
  have hC : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ), (constMatrix (Q.Entry d) M).map
      (toLocus (Q := Q) (d := d)) = M.map (algebraMap ℂ (FramedLocusRing ℂ Q d)) := fun M =>
    Matrix.ext fun i j => (toLocus (Q := Q) (d := d)).commutes (M i j)
  have h1 : (FramedLocusRing.gen ℂ Q d a).map (((FramedLocusRing.action Q d).atVertex w).act
      (envelopingAlgebra.ι _ ℂ u)) =
        ((coordMatrix a).map (naturalDerivation w u)).map (toLocus (Q := Q) (d := d)) :=
    Matrix.ext fun i j => (locusAction_toLocus w (envelopingAlgebra.ι _ ℂ u) _).trans
      (congrArg toLocus (derivationAct_ι (A := MvPolynomial (Q.Entry d) ℂ) _
        (naturalDerivation w) u _))
  have h2 : (coordMatrix a).map (naturalDerivation w u) = bracketWith
      (vertexMatrix w (Q.doubledSource a) (lieVectorRep (d w) u))
      (vertexMatrix w (Q.doubledTarget a) (lieVectorRep (d w) u)) (coordMatrix a) :=
    map_familyDerivation _ a
  have h3 : (coordMatrix a).map (toLocus (Q := Q) (d := d)) = FramedLocusRing.gen ℂ Q d a := rfl
  rw [h1, h2, bracketWith]
  refine (Matrix.map_sub (toLocus (Q := Q) (d := d)) (map_sub _) _ _).trans
    (congrArg₂ (· - ·) ?_ ?_)
  · exact (Matrix.map_mul (f := toLocus (Q := Q) (d := d))).trans
      (congrArg₂ (fun M N => M * N) (hC _) h3)
  · exact (Matrix.map_mul (f := toLocus (Q := Q) (d := d))).trans
      (congrArg₂ (fun M N => M * N) h3 (hC _))

/-- An element of `𝔤𝔩_(d w)` differentiates the trace of a product of two matrices. -/
theorem act_trace_mul {m n : ℕ} (w : Q.I₀) (u : (gl (d w)).lieAlgebra ℂ)
    (X : Matrix (Fin m) (Fin n) (FramedLocusRing ℂ Q d))
    (Y : Matrix (Fin n) (Fin m) (FramedLocusRing ℂ Q d)) :
    let D := ((FramedLocusRing.action Q d).atVertex w).act (envelopingAlgebra.ι _ ℂ u)
    D (X * Y).trace = (X.map D * Y + X * Y.map D).trace := by
  intro D
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply,
    map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    ActionSanity.act_ι_mul _ w u _ _

/-- The trace of a commutator vanishes. -/
theorem trace_commutator {R : Type*} [CommRing R] {n : ℕ} (S X : Matrix (Fin n) (Fin n) R) :
    (S * X - X * S).trace = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- The traces that arise from a cycle of length two cancel. -/
theorem trace_cycle {R : Type*} [CommRing R] {m n : ℕ} (S : Matrix (Fin m) (Fin m) R)
    (T : Matrix (Fin n) (Fin n) R) (X : Matrix (Fin m) (Fin n) R) (Y : Matrix (Fin n) (Fin m) R) :
    ((S * X - X * T) * Y + X * (T * Y - Y * S)).trace = 0 := by
  rw [Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc X T Y, sub_add_sub_cancel, trace_sub,
    Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, sub_self]

/-- **The trace of a cycle is an invariant function**: the action kills the trace of the composite
of an arrow and its reverse. -/
theorem action_trace (w : Q.I₀) (u : (gl (d w)).lieAlgebra ℂ) (e : Q.I₁) :
    ((FramedLocusRing.action Q d).atVertex w).act (envelopingAlgebra.ι _ ℂ u)
      (forth ℂ Q d e * back ℂ Q d e).trace = 0 := by
  let D := ((FramedLocusRing.action Q d).atVertex w).act (envelopingAlgebra.ι _ ℂ u)
  have h1 : (forth ℂ Q d e).map D =
      (matrixAt w (Q.s e) u)ᵀ * forth ℂ Q d e - forth ℂ Q d e * (matrixAt w (Q.t e) u)ᵀ :=
    action_gen w u (.inl e)
  have h2 : (back ℂ Q d e).map D =
      (matrixAt w (Q.t e) u)ᵀ * back ℂ Q d e - back ℂ Q d e * (matrixAt w (Q.s e) u)ᵀ :=
    action_gen w u (.inr e)
  refine (act_trace_mul w u _ _).trans ?_
  rw [h1, h2]
  exact trace_cycle _ _ _ _

/-- **The trace of a loop is an invariant function.** -/
theorem action_loop (N : ℕ) (u : (gl N).lieAlgebra ℂ) :
    ((FramedLocusRing.action oneLoop fun _ => N).atVertex 0).act (envelopingAlgebra.ι _ ℂ u)
      (Matrix.trace (n := Fin N) (forth ℂ oneLoop (fun _ => N) 0)) = 0 := by
  let D := ((FramedLocusRing.action oneLoop fun _ => N).atVertex 0).act
    (envelopingAlgebra.ι _ ℂ u)
  let X : Matrix (Fin N) (Fin N) (FramedLocusRing ℂ oneLoop fun _ => N) :=
    forth ℂ oneLoop (fun _ => N) 0
  let S : Matrix (Fin N) (Fin N) (FramedLocusRing ℂ oneLoop fun _ => N) :=
    (matrixAt (Q := oneLoop) (d := fun _ => N) 0 0 u)ᵀ
  have h1 : X.map D = S * X - X * S := action_gen (Q := oneLoop) (d := fun _ => N) 0 u (.inl 0)
  have h2 : D X.trace = (X.map D).trace := by
    simp only [Matrix.trace, map_sum]
    rfl
  exact h2.trans ((congrArg Matrix.trace h1).trans (trace_commutator S X))

end Supplements.HamiltonianLocusSanity

end
