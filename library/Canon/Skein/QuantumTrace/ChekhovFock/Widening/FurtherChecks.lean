import Canon.Skein.QuantumTrace.ChekhovFock

noncomputable section

open CombinatorialTriangulation LinearMap.BilinForm.QuantumTorus

namespace ChekhovFockAgreement

section QuantumTorus

variable {R : Type*} [CommRing R] {E : Type*} [AddCommGroup E] {ω : Rˣ}
  {B : LinearMap.BilinForm ℤ E}

/-- `Z_a Z_b = ω^{(a,b)} Z_{a+b}` in `T_ω(E)`.
Catalogue: qt-def-balanced-monomial-z-k-and-the-edge-generator-x-e. -/
theorem monomial_mul (a b : E) :
    monomial R ω B a * monomial R ω B b = algebraMap R _ ↑(ω ^ B a b) * monomial R ω B (a + b) := by
  simp only [monomial]
  rw [← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _), ← map_mul]
  exact RingQuot.mkAlgHom_rel R (Or.inl ⟨a, b, rfl, rfl⟩)

/-- `Z_0 = 1` in `T_ω(E)`.
Catalogue: qt-def-balanced-monomial-z-k-and-the-edge-generator-x-e. -/
theorem monomial_zero : monomial R ω B 0 = 1 :=
  Eq.trans (RingQuot.mkAlgHom_rel R (Or.inr ⟨rfl, rfl⟩)) (map_one _)

/-- `map f (Z_a) = Z_{f a}`.
Catalogue: qt-def-balanced-monomial-z-k-and-the-edge-generator-x-e. -/
theorem map_monomial {F : Type*} [AddCommGroup F] {ω' : Rˣ} {B' : LinearMap.BilinForm ℤ F}
    (f : E →+ F) (hf : ∀ a b, ω' ^ B' (f a) (f b) = ω ^ B a b) (a : E) :
    LinearMap.BilinForm.QuantumTorus.map f hf (monomial R ω B a) = monomial R ω' B' (f a) := by
  simp [LinearMap.BilinForm.QuantumTorus.map, monomial]

/-- `Z_{a+b} = ω^{-(a,b)} Z_a Z_b` in `T_ω(E)`.
Catalogue: qt-def-balanced-monomial-z-k-and-the-edge-generator-x-e. -/
theorem monomial_add (a b : E) :
    monomial R ω B (a + b) =
      algebraMap R _ ↑(ω ^ (-B a b)) * (monomial R ω B a * monomial R ω B b) := by
  rw [monomial_mul, ← mul_assoc, ← map_mul, ← Units.val_mul, ← zpow_add, neg_add_cancel,
    zpow_zero, Units.val_one, map_one, one_mul]

/-- The ordered product of monomials: `Z_{x_0} ⋯ Z_{x_{n-1}} = ω^{Σ_{i<j} (x_i,x_j)} Z_{Σ x_i}`,
read as `Z_{Σ x_i} = ω^{-Σ_{i<j} (x_i,x_j)} Z_{x_0} ⋯ Z_{x_{n-1}}`.
Catalogue: qt-def-balanced-monomial-z-k-and-the-edge-generator-x-e. -/
theorem monomial_sum_eq_ofFn_prod : ∀ {n : ℕ} (x : Fin n → E),
    monomial R ω B (∑ i, x i) =
      algebraMap R _ ↑(ω ^ (-∑ i, ∑ j, if i < j then B (x i) (x j) else 0)) *
        (List.ofFn fun i => monomial R ω B (x i)).prod
  | 0, x => by simp [monomial_zero]
  | n + 1, x => by
    have hexp : -B (x 0) (∑ i : Fin n, x i.succ) +
        -∑ i : Fin n, ∑ j : Fin n, (if i < j then B (x i.succ) (x j.succ) else 0) =
        -∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if i < j then B (x i) (x j) else 0 := by
      simp only [Fin.sum_univ_succ, if_false, Fin.succ_pos, if_true,
        Fin.succ_lt_succ_iff, Fin.not_lt_zero, map_sum, zero_add]
      ring
    rw [Fin.sum_univ_succ, monomial_add, monomial_sum_eq_ofFn_prod (fun i => x i.succ),
      List.ofFn_succ, List.prod_cons, Algebra.left_comm, ← mul_assoc, ← map_mul, ← Units.val_mul,
      ← zpow_add, hexp]

/-- The unit `Z_a` of `T_ω(E)` when `(a,a) = 0`, with inverse `Z_{-a}`.
Catalogue: qt-def-balanced-monomial-z-k-and-the-edge-generator-x-e. -/
def monomialUnit (a : E) (ha : B a a = 0) : (LinearMap.BilinForm.QuantumTorus R ω B)ˣ where
  val := monomial R ω B a
  inv := monomial R ω B (-a)
  val_inv := by
    rw [monomial_mul, add_neg_cancel, map_neg, ha, neg_zero, zpow_zero, Units.val_one, map_one,
      one_mul, monomial_zero]
  inv_val := by
    rw [monomial_mul, neg_add_cancel, map_neg, LinearMap.neg_apply, ha, neg_zero, zpow_zero,
      Units.val_one, map_one, one_mul, monomial_zero]

/-- The unit `Z_a` has value `Z_a`.
Catalogue: qt-def-balanced-monomial-z-k-and-the-edge-generator-x-e. -/
theorem monomialUnit_val (a : E) (ha : B a a = 0) :
    (monomialUnit (R := R) (ω := ω) a ha : LinearMap.BilinForm.QuantumTorus R ω B) =
      monomial R ω B a := rfl

/-- `(Z_a)^n = Z_{n a}` for `n : ℤ` when `(a,a) = 0`.
Catalogue: qt-def-balanced-monomial-z-k-and-the-edge-generator-x-e. -/
theorem monomialUnit_zpow (a : E) (ha : B a a = 0) (n : ℤ) :
    ((monomialUnit (R := R) (ω := ω) a ha ^ n : (LinearMap.BilinForm.QuantumTorus R ω B)ˣ) :
      LinearMap.BilinForm.QuantumTorus R ω B) = monomial R ω B (n • a) := by
  have hself : ∀ m : ℤ, B (m • a) (m • a) = 0 := fun m => by
    rw [map_zsmul, map_zsmul, LinearMap.smul_apply, ha, smul_zero, smul_zero]
  have hnat : ∀ m : ℕ, monomialUnit (R := R) (ω := ω) a ha ^ m =
      monomialUnit ((m : ℤ) • a) (hself m) := fun m => by
    induction m with
    | zero => ext; simp [monomialUnit, monomial_zero]
    | succ m ih =>
      rw [pow_succ, ih]; ext
      simp only [Units.val_mul, monomialUnit_val]
      rw [monomial_mul, map_zsmul, LinearMap.smul_apply, ha, smul_zero, zpow_zero, Units.val_one,
        map_one, one_mul, Nat.cast_succ, add_smul, one_smul]
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast, hnat]; rfl
  | negSucc m =>
    rw [zpow_negSucc, hnat]
    change monomial R ω B (-(((m + 1 : ℕ) : ℤ) • a)) = _
    rw [Int.negSucc_eq, neg_smul]; push_cast; rfl

end QuantumTorus

section WeilPetersson

variable (Δ : CombinatorialTriangulation)

/-- `a_{e,e'}`: the number of corners `(T, i)` with `side T i = e` and `side T (i+1) = e'`, that is,
where `e'` follows `e` counter-clockwise.
Catalogue: qt-def-weil-petersson-form-combinatorial-chekhov-fock-version. -/
def cornerCount (e e' : Δ.Edge) : ℕ :=
  (Finset.univ.filter fun p : Δ.Face × Fin 3 =>
    Δ.side p.1 p.2 = e ∧ Δ.side p.1 (p.2 + 1) = e').card

/-- The number of faces `T` in which `e'` follows `e` counter-clockwise at some corner.
Catalogue: qt-def-weil-petersson-form-combinatorial-chekhov-fock-version. -/
def faceCount (e e' : Δ.Edge) : ℕ :=
  (Finset.univ.filter fun T : Δ.Face => ∃ i, Δ.side T i = e ∧ Δ.side T (i + 1) = e').card

/-- The Weil–Petersson form summed over the corners of the faces.
Catalogue: qt-def-weil-petersson-form-combinatorial-chekhov-fock-version. -/
theorem weilPetersson_apply (k l : Δ.Edge → ℤ) :
    Δ.weilPetersson k l = ∑ T, ∑ i : Fin 3,
      (k (Δ.side T i) * l (Δ.side T (i + 1)) - k (Δ.side T (i + 1)) * l (Δ.side T i)) := by
  simp [weilPetersson]

/-- Summing against `a_{e,e'}` is summing over the corners.
Catalogue: qt-def-weil-petersson-form-combinatorial-chekhov-fock-version. -/
theorem sum_mul_cornerCount (f : Δ.Edge → Δ.Edge → ℤ) :
    ∑ e, ∑ e', f e e' * (cornerCount Δ e e' : ℤ) =
      ∑ T, ∑ i : Fin 3, f (Δ.side T i) (Δ.side T (i + 1)) := by
  rw [← Fintype.sum_prod_type' (fun T i => f (Δ.side T i) (Δ.side T (i + 1)))]
  have hp : ∀ p : Δ.Face × Fin 3, f (Δ.side p.1 p.2) (Δ.side p.1 (p.2 + 1)) =
      ∑ e, ∑ e', if Δ.side p.1 p.2 = e ∧ Δ.side p.1 (p.2 + 1) = e' then f e e' else 0 := fun p => by
    rw [Fintype.sum_eq_single (Δ.side p.1 p.2)
        (fun e he => Finset.sum_eq_zero fun e' _ => if_neg fun h => he h.1.symm),
      Fintype.sum_eq_single (Δ.side p.1 (p.2 + 1)) (fun e' he' => if_neg fun h => he' h.2.symm),
      if_pos ⟨rfl, rfl⟩]
  rw [Finset.sum_congr rfl fun p _ => hp p]
  conv_rhs => rw [Finset.sum_comm]; arg 2; ext e; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm,
    cornerCount]

/-- The dictionary: `(k, l)^{WP} = Σ_{e,e'} k(e) l(e') (a_{e,e'} − a_{e',e})`, with
`a_{e,e'}` the number of corners `(T, i)` such that `side T i = e` and `side T (i+1) = e'`.
Catalogue: qt-def-weil-petersson-form-combinatorial-chekhov-fock-version. -/
theorem weilPetersson_eq_sum_cornerCount (k l : Δ.Edge → ℤ) :
    Δ.weilPetersson k l =
      ∑ e, ∑ e', k e * l e' * ((cornerCount Δ e e' : ℤ) - cornerCount Δ e' e) := by
  have h1 := sum_mul_cornerCount Δ fun e e' => k e * l e'
  have h2 := sum_mul_cornerCount Δ fun e e' => k e' * l e
  rw [Finset.sum_comm] at h2
  simp only [mul_sub, Finset.sum_sub_distrib, h1, h2, weilPetersson_apply]

/-- For `e ≠ e'`, at most one corner of a face has `e'` following `e`: the two counts agree.
Catalogue: qt-def-weil-petersson-form-combinatorial-chekhov-fock-version. -/
theorem cornerCount_eq_faceCount {e e' : Δ.Edge} (h : e ≠ e') :
    cornerCount Δ e e' = faceCount Δ e e' := by
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · rintro ⟨T, i⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨i, hp⟩
  · rintro ⟨T, i⟩ hp ⟨T', j⟩ hq (rfl : T = T')
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    obtain ⟨hi, hi'⟩ := hp
    obtain ⟨hj, hj'⟩ := hq
    refine Prod.ext rfl ?_
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; apply h; simp_all)
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    obtain ⟨i, hi⟩ := hT
    exact ⟨(T, i), by simpa using hi, rfl⟩

/-- The dictionary with `a_{e,e'}` counting faces: `(k, l)^{WP} = Σ_{e,e'} k(e) l(e')
(a_{e,e'} − a_{e',e})`, `a_{e,e'} = #{T | ∃ i, side T i = e ∧ side T (i+1) = e'}`.
Catalogue: qt-def-weil-petersson-form-combinatorial-chekhov-fock-version. -/
theorem weilPetersson_eq_sum_faceCount (k l : Δ.Edge → ℤ) :
    Δ.weilPetersson k l =
      ∑ e, ∑ e', k e * l e' * ((faceCount Δ e e' : ℤ) - faceCount Δ e' e) := by
  rw [weilPetersson_eq_sum_cornerCount]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
  rcases eq_or_ne e e' with rfl | h
  · simp
  · rw [cornerCount_eq_faceCount Δ h, cornerCount_eq_faceCount Δ h.symm]

/-- The Weil–Petersson form is alternating.
Catalogue: qt-def-weil-petersson-form-combinatorial-chekhov-fock-version. -/
theorem weilPetersson_self (k : Δ.Edge → ℤ) : Δ.weilPetersson k k = 0 := by
  simp [weilPetersson_apply, mul_comm]

end WeilPetersson

section Gluing

variable {Δ : CombinatorialTriangulation} (a b : Δ.Edge)

/-- The map `E(Δ) → E(Δ)` sending `b` to `a` and fixing the rest.
Catalogue: qt-def-gluing-map-a-b-for-balanced-chekhov-fock-algebras. -/
def glueEdge (e : Δ.Edge) : Δ.Edge := if e = b then a else e

/-- The relation `a ∼ b` on `E(Δ)`.
Catalogue: qt-def-gluing-map-a-b-for-balanced-chekhov-fock-algebras. -/
def glueSetoid : Setoid Δ.Edge := Setoid.ker (glueEdge a b)

/-- `a ∼ b` is decidable.
Catalogue: qt-def-gluing-map-a-b-for-balanced-chekhov-fock-algebras. -/
instance glueSetoid_decidableRel : DecidableRel (glueSetoid a b).r := fun e e' =>
  inferInstanceAs (Decidable (glueEdge a b e = glueEdge a b e'))

variable {a b}

/-- `e ∼ e'` exactly when `e = e'` or `{e, e'} = {a, b}`.
Catalogue: qt-def-gluing-map-a-b-for-balanced-chekhov-fock-algebras. -/
theorem glueSetoid_iff (hab : a ≠ b) (e e' : Δ.Edge) :
    glueSetoid a b e e' ↔ e = e' ∨ (e = a ∧ e' = b) ∨ (e = b ∧ e' = a) := by
  change glueEdge a b e = glueEdge a b e' ↔ _
  unfold glueEdge
  split_ifs with h1 h2 h2 <;> subst_vars <;> tauto

/-- The class of `e` under `a ∼ b`: `{a, b}` when `e` is `a` or `b`, else `{e}`.
Catalogue: qt-def-gluing-map-a-b-for-balanced-chekhov-fock-algebras. -/
theorem glueEdge_eq_iff (hab : a ≠ b) (x e : Δ.Edge) :
    glueEdge a b x = glueEdge a b e ↔
      (if e = a ∨ e = b then x = a ∨ x = b else x = e) := by
  unfold glueEdge
  by_cases hx : x = b <;> by_cases he : e = b <;> by_cases hea : e = a <;>
    by_cases hxa : x = a <;> simp_all <;>
    exact ⟨fun h => absurd h.symm hea, fun h => absurd h.symm he⟩

variable (a b)

/-- `Δ_{a#b}` as a quotient: edges `E(Δ)/(a ∼ b)`, the same faces, each side the class of the side
of `Δ`. For boundary edges `a`, `b` (each a side once) every class is a side once or twice.
Catalogue: qt-def-gluing-map-a-b-for-balanced-chekhov-fock-algebras. -/
abbrev glued (ha : Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = a} = 1)
    (hb : Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = b} = 1) : CombinatorialTriangulation
        where
  Edge := Quotient (glueSetoid a b)
  Face := Δ.Face
  fintypeEdge := Quotient.fintype _
  decidableEqEdge := inferInstance
  side T i := Quotient.mk _ (Δ.side T i)
  card_side q := by
    induction q using Quotient.inductionOn with
    | h e =>
    by_cases hab : a = b
    · subst hab
      have key : ∀ x, (Quotient.mk (glueSetoid a a) x = Quotient.mk _ e) ↔ x = e := fun x => by
        rw [Quotient.eq]; change glueEdge a a x = glueEdge a a e ↔ _; unfold glueEdge
        split_ifs <;> subst_vars <;> tauto
      simp only [key]
      exact Δ.card_side e
    · have key : ∀ x, (Quotient.mk (glueSetoid a b) x = Quotient.mk _ e) ↔
          (if e = a ∨ e = b then x = a ∨ x = b else x = e) := fun x => by
        rw [Quotient.eq]; exact glueEdge_eq_iff hab x e
      simp only [key]
      split_ifs with he
      · have hdisj : Disjoint (fun p : Δ.Face × Fin 3 => Δ.side p.1 p.2 = a)
            (fun p => Δ.side p.1 p.2 = b) := by
          rw [Pi.disjoint_iff]; intro p; rw [Prop.disjoint_iff]
          rintro ⟨h1, h2⟩; exact hab (h1.symm.trans h2)
        rw [Nat.card_congr (subtypeOrEquiv _ _ hdisj), Nat.card_sum, ha, hb]
        simp
      · exact Δ.card_side e

/-- For distinct boundary edges `a ≠ b`, the quotient `Δ_{a#b}` carries a `Gluing`: the edge map is
the quotient map and the faces are the same.
Catalogue: qt-def-gluing-map-a-b-for-balanced-chekhov-fock-algebras. -/
def gluedGluing (hab : a ≠ b) (ha : Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = a} = 1)
    (hb : Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = b} = 1) :
    Δ.Gluing (glued a b ha hb) a b where
  a_ne_b := hab
  card_eq_one e he := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl
    exacts [ha, hb]
  edgeMap := Quotient.mk (glueSetoid a b)
  faceEquiv := Equiv.refl _
  side_faceEquiv _ _ := rfl
  edgeMap_eq_iff e e' := (Quotient.eq (r := glueSetoid a b)).trans (glueSetoid_iff hab e e')

variable {a b} {Δ' : CombinatorialTriangulation}

/-- The quotient `Δ_{a#b}` built from the boundary data of a gluing `g`.
Catalogue: qt-def-gluing-map-a-b-for-balanced-chekhov-fock-algebras. -/
abbrev gluedOf (g : Δ.Gluing Δ' a b) : CombinatorialTriangulation :=
  glued a b (g.card_eq_one a (by simp)) (g.card_eq_one b (by simp))

/-- The gluing of `Δ_{a#b}` built from the boundary data of a gluing `g`.
Catalogue: qt-def-gluing-map-a-b-for-balanced-chekhov-fock-algebras. -/
abbrev gluedGluingOf (g : Δ.Gluing Δ' a b) : Δ.Gluing (gluedOf g) a b :=
  gluedGluing a b g.a_ne_b _ _

/-- The edge map of a gluing is onto: every edge of `Δ'` is a side of a face.
Catalogue: qt-def-gluing-map-a-b-for-balanced-chekhov-fock-algebras. -/
theorem edgeMap_surjective (g : Δ.Gluing Δ' a b) : Function.Surjective g.edgeMap := fun e' => by
  have h := Δ'.card_side e'
  have : 0 < Nat.card {p : Δ'.Face × Fin 3 // Δ'.side p.1 p.2 = e'} := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; omega
  obtain ⟨⟨⟨T, i⟩, hp⟩⟩ := Nat.card_pos_iff.1 this |>.1
  exact ⟨Δ.side (g.faceEquiv.symm T) i, by rw [← g.side_faceEquiv, Equiv.apply_symm_apply, hp]⟩

/-- The edge bijection `E(Δ)/(a ∼ b) ≃ E(Δ')` induced by a gluing `g`.
Catalogue: qt-def-gluing-map-a-b-for-balanced-chekhov-fock-algebras. -/
def gluedEdgeEquiv (g : Δ.Gluing Δ' a b) : (gluedOf g).Edge ≃ Δ'.Edge :=
  Equiv.ofBijective
    (Quotient.lift g.edgeMap fun x y h =>
      (g.edgeMap_eq_iff x y).2 ((glueSetoid_iff g.a_ne_b x y).1 h))
    ⟨fun p q => Quotient.inductionOn₂ p q fun x y h =>
      Quotient.sound ((glueSetoid_iff g.a_ne_b x y).2 ((g.edgeMap_eq_iff x y).1 h)),
     fun e' => by
      obtain ⟨e, he⟩ := edgeMap_surjective g e'
      exact ⟨Quotient.mk _ e, he⟩⟩

/-- Every `Δ'` carrying a gluing `g` is isomorphic to the quotient `Δ_{a#b}`, compatibly with
`edgeMap` and `faceEquiv`: there are bijections of edges and of faces that carry the sides of
`Δ_{a#b}` to those of `Δ'`, the quotient's edge map to `g.edgeMap`, and the quotient's face
bijection to `g.faceEquiv`.
Catalogue: qt-def-gluing-map-a-b-for-balanced-chekhov-fock-algebras. -/
theorem exists_iso_glued (g : Δ.Gluing Δ' a b) :
    ∃ φ : (gluedOf g).Edge ≃ Δ'.Edge, ∃ ψ : (gluedOf g).Face ≃ Δ'.Face,
      (∀ e, φ ((gluedGluingOf g).edgeMap e) = g.edgeMap e) ∧
      (∀ T, ψ ((gluedGluingOf g).faceEquiv T) = g.faceEquiv T) ∧
      ∀ T i, Δ'.side (ψ T) i = φ ((gluedOf g).side T i) :=
  ⟨gluedEdgeEquiv g, g.faceEquiv, fun _ => rfl, fun _ => rfl, fun T i => g.side_faceEquiv T i⟩

end Gluing

section BalancedMonomial

variable (R : Type*) [CommRing R] (Δ : CombinatorialTriangulation) (ω : Rˣ)

/-- The algebra map `Z_ω(Σ,Δ) → T_ω(ℤ^{E(Δ)}, (·,·)^{WP})` induced by `K_Δ ⊆ ℤ^{E(Δ)}`.
Catalogue: qt-def-balanced-monomial-z-k-and-the-edge-generator-x-e. -/
def toEdgeTorus :
    Δ.BalancedChekhovFock R ω →ₐ[R] LinearMap.BilinForm.QuantumTorus R ω Δ.weilPetersson :=
  LinearMap.BilinForm.QuantumTorus.map Δ.balancedMaps.subtype.toAddMonoidHom fun _ _ => rfl

/-- The edge unit `Z_e = Z_{δ_e}` of `T_ω(ℤ^{E(Δ)}, (·,·)^{WP})`.
Catalogue: qt-def-balanced-monomial-z-k-and-the-edge-generator-x-e. -/
def edgeUnit (e : Δ.Edge) : (LinearMap.BilinForm.QuantumTorus R ω Δ.weilPetersson)ˣ :=
  monomialUnit (Pi.single e 1) (weilPetersson_self Δ _)

/-- Under the map induced by `K_Δ ⊆ ℤ^{E(Δ)}`, `Z^k` is `Z_k`.
Catalogue: qt-def-balanced-monomial-z-k-and-the-edge-generator-x-e. -/
theorem toEdgeTorus_balancedMonomial (k : Δ.balancedMaps) :
    toEdgeTorus R Δ ω (Δ.balancedMonomial R ω k) = monomial R ω Δ.weilPetersson k :=
  map_monomial _ _ k

/-- The balanced monomial as an ordered product: for any ordering `e_0, …, e_{n-1}` of the edges,
under the map into `T_ω(ℤ^{E(Δ)}, (·,·)^{WP})` induced by `K_Δ ⊆ ℤ^{E(Δ)}`,
`Z^k = ω^{-Σ_{i<j} k(e_i) k(e_j) (e_i,e_j)} Z_{e_0}^{k(e_0)} ⋯ Z_{e_{n-1}}^{k(e_{n-1})}`.
Catalogue: qt-def-balanced-monomial-z-k-and-the-edge-generator-x-e. -/
theorem toEdgeTorus_balancedMonomial_eq_prod {n : ℕ} (σ : Fin n ≃ Δ.Edge) (k : Δ.balancedMaps) :
    toEdgeTorus R Δ ω (Δ.balancedMonomial R ω k) =
      algebraMap R _ ↑(ω ^ (-∑ i, ∑ j, if i < j then
          k.1 (σ i) * k.1 (σ j) * Δ.weilPetersson (Pi.single (σ i) 1) (Pi.single (σ j) 1)
        else 0)) *
        (List.ofFn fun i => ((edgeUnit R Δ ω (σ i) ^ k.1 (σ i) :
          (LinearMap.BilinForm.QuantumTorus R ω Δ.weilPetersson)ˣ) :
            LinearMap.BilinForm.QuantumTorus R ω Δ.weilPetersson)).prod := by
  have hk : (k : Δ.Edge → ℤ) = ∑ i, k.1 (σ i) • (Pi.single (σ i) 1 : Δ.Edge → ℤ) := by
    rw [Equiv.sum_comp σ (fun e => k.1 e • (Pi.single e 1 : Δ.Edge → ℤ))]
    ext e; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [toEdgeTorus_balancedMonomial, hk]
  rw [monomial_sum_eq_ofFn_prod]
  simp only [edgeUnit, monomialUnit_zpow, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
  congr 5
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

end BalancedMonomial

end ChekhovFockAgreement
