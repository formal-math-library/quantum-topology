/-
Tests for the algebra `U̇`.
-/
import Canon.QuantumGroup.IdempotentedAlgebra
import Canon.Lemmas.QuantumGroup.IdempotentedAlgebra
import Canon.Lemmas.QuantumGroup.Idempotented
import Canon.Lemmas.QuantumGroup.IdempotentedFormExists
import Canon.Lemmas.QuantumGroup.IdempotentedSl2
import Canon.Lemmas.QuantumGroup.IdempotentedSl2Iso
import Canon.Lemmas.QuantumGroup.IdempotentedSerreTwo
import Canon.Lemmas.QuantumGroup.CartanExamples

/-!
# Tests for the algebra `U̇`

For `x` in a weight space `1_mu U̇ 1_lam` the element of the algebra that it gives is written
`Udot.ofHom C α h lam mu x`; the idempotent `1_lam` of the algebra is `Udot.idem C α h lam`, and
the generators `E_i 1_lam`, `F_i 1_lam` are `Udot.genE C α h i lam mu hw`, `Udot.genF C α h i lam
mu hw`, where `mu = lam ± α i` is the left weight.

* The product is bilinear over `ℚ(q)`; on two homogeneous elements it is the product of weight
  spaces when the middle weights agree and zero otherwise; the idempotents are pairwise
  orthogonal; `1_nu x = x` or `0` according to the left weight of `x`, and `x 1_nu = x` or `0`
  according to its right weight; `1_mu x 1_lam` is the component of `x` in `1_mu U̇ 1_lam`, and
  the weight spaces embed.
* `1_(lam + α_i) E_i 1_lam = E_i 1_lam = E_i 1_lam 1_lam`, likewise for `F_i`, and the commutator
  relation `E_i F_i 1_lam - F_i E_i 1_lam = [⟨h_i, lam⟩]_i 1_lam` as an identity of products in
  the algebra.
* For a root datum the idempotents are not zero, and when there are infinitely many weights the
  algebra has neither a left nor a right unit; outside root data the algebra is zero.
* Rank one (weights `ℤ`, simple root `2`, simple coroot the identity): `E 1_lam` is not zero,
  `(E 1_mu) (E 1_lam)` is not zero, there is no unit, and the algebra is not commutative.
* Two indices `i ≠ j`: `E_i F_j 1_lam = F_j E_i 1_lam`; the generators `E_i 1`, `E_j 1` commute
  when `a_ij = 0` and, for a root datum, only then; when `a_ij = -1` the quantum Serre relation
  `E_i E_i E_j 1_lam - c E_i E_j E_i 1_lam + E_j E_i E_i 1_lam = 0` between products of three
  generators holds with `c = q_i + q_i⁻¹`, likewise for the `F`s, and for a root datum it holds
  with no other coefficient `c`; when `a_ij` is neither `0` nor `-1` it holds, for a root datum,
  with no coefficient at all.  With numerals: `c = q + q⁻¹` in type `A₂`, and `c = q² + q⁻²` for
  the long simple root of type `B₂`, whose symmetrizer is `2`, while for the short simple root of
  type `B₂`, where `a_12 = -2`, there is no such relation.
* For `sl₂` the algebra maps to `QuantumGroup.Sl2Dot.Udot`, the idempotented form cut out of
  `U_q(sl₂)` with idempotents adjoined: the map is multiplicative and bijective, and it sends
  `1_lam`, `E 1_lam`, `F 1_lam` to the elements of the same names.
-/

namespace QuantumGroup

namespace Udot

section General

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] [DecidableEq X]
  (α : I → X) (h : I → X →+ ℤ)

/-- The inclusion of the weight space `1_mu U̇ 1_lam` into the algebra `U̇`. -/
noncomputable def ofHom (lam mu : X) : Hom C α h lam mu →ₗ[RatFunc ℚ] Total C α h :=
  DirectSum.lof (RatFunc ℚ) (X × X) (fun p : X × X => Hom C α h p.1 p.2) (lam, mu)

/-- The unit `1_lam` of the weight space `1_lam U̇ 1_lam`. -/
noncomputable def one (lam : X) : Hom C α h lam lam :=
  UdotOver.one C α h (RatFunc ℚ) indeterminate lam

/-- The idempotent `1_lam` of the algebra `U̇`: the unit of the weight space `1_lam U̇ 1_lam`. -/
noncomputable def idem (lam : X) : Total C α h :=
  ofHom C α h lam lam (one C α h lam)

omit [DecidableEq X] in
theorem wtDiv_E (i : I) : wtDiv α [((1 : ℤˣ), i, 1)] = α i := by
  simp [wtDiv]

omit [DecidableEq X] in
theorem wtDiv_F (i : I) : wtDiv α [((-1 : ℤˣ), i, 1)] = -α i := by
  simp [wtDiv]

/-- The generator `E_i 1_lam` in the weight space `1_mu U̇ 1_lam`, where `mu = lam + α i`: the
class of the one-letter word `E_i`. -/
noncomputable def homE (i : I) (lam mu : X) (hw : lam + α i = mu) : Hom C α h lam mu :=
  UdotOver.divWord C α h (RatFunc ℚ) indeterminate [(1, i, 1)] lam mu
    ((congrArg (lam + ·) (wtDiv_E α i)).trans hw)

/-- The generator `F_i 1_lam` in the weight space `1_mu U̇ 1_lam`, where `mu = lam - α i`: the
class of the one-letter word `F_i`. -/
noncomputable def homF (i : I) (lam mu : X) (hw : lam - α i = mu) : Hom C α h lam mu :=
  UdotOver.divWord C α h (RatFunc ℚ) indeterminate [(-1, i, 1)] lam mu
    (((congrArg (lam + ·) (wtDiv_F α i)).trans (sub_eq_add_neg lam (α i)).symm).trans hw)

/-- The generator `E_i 1_lam` as an element of the algebra `U̇`; its left weight is
`mu = lam + α i`. -/
noncomputable def genE (i : I) (lam mu : X) (hw : lam + α i = mu) : Total C α h :=
  ofHom C α h lam mu (homE C α h i lam mu hw)

/-- The generator `F_i 1_lam` as an element of the algebra `U̇`; its left weight is
`mu = lam - α i`. -/
noncomputable def genF (i : I) (lam mu : X) (hw : lam - α i = mu) : Total C α h :=
  ofHom C α h lam mu (homF C α h i lam mu hw)

omit [DecidableEq X] in
theorem one_comp (lam mu : X) (x : Hom C α h lam mu) :
    comp C α h lam mu mu (one C α h mu) x = x :=
  UdotOver.one_comp C α h (RatFunc ℚ) indeterminate lam mu x

omit [DecidableEq X] in
theorem comp_one (lam mu : X) (x : Hom C α h lam mu) :
    comp C α h lam lam mu x (one C α h lam) = x :=
  UdotOver.comp_one C α h (RatFunc ℚ) indeterminate lam mu x

theorem ofHom_apply_same (lam mu : X) (x : Hom C α h lam mu) :
    (ofHom C α h lam mu x) (lam, mu) = x :=
  DirectSum.of_eq_same (β := fun p : X × X => Hom C α h p.1 p.2) (lam, mu) x

theorem ofHom_apply_of_ne (a b lam mu : X) (hne : ((a, b) : X × X) ≠ (lam, mu))
    (x : Hom C α h a b) : (ofHom C α h a b x) (lam, mu) = 0 :=
  DirectSum.of_eq_of_ne (β := fun p : X × X => Hom C α h p.1 p.2) (a, b) (lam, mu) x hne.symm

/-- Scalars of `ℚ(q)` move out of the left factor of a product. -/
theorem smul_mul_eq (c : RatFunc ℚ) (x y : Total C α h) : (c • x) * y = c • (x * y) :=
  LinearMap.map_smul₂ (mulHom C α h) c x y

/-- Scalars of `ℚ(q)` move out of the right factor of a product. -/
theorem mul_smul_eq (c : RatFunc ℚ) (x y : Total C α h) : x * (c • y) = c • (x * y) :=
  map_smul (mulHom C α h x) c y

/-- On homogeneous elements with matching middle weight the product of `U̇` is the product of
weight spaces: for `x` in `1_nu U̇ 1_mu` and `y` in `1_mu U̇ 1_lam` it is `x y` in
`1_nu U̇ 1_lam`. -/
theorem ofHom_mul_ofHom (lam mu nu : X) (x : Hom C α h mu nu) (y : Hom C α h lam mu) :
    ofHom C α h mu nu x * ofHom C α h lam mu y =
      ofHom C α h lam nu (comp C α h lam mu nu x y) :=
  HomSum.mul_of_of_same (RatFunc ℚ) (comp C α h) lam mu nu x y

/-- The product of homogeneous elements whose middle weights differ is zero: `x y = 0` for `x`
in `1_nu U̇ 1_mu` and `y` in `1_mu' U̇ 1_lam` with `mu' ≠ mu`. -/
theorem ofHom_mul_ofHom_of_ne (lam mu mu' nu : X) (hmu : mu' ≠ mu) (x : Hom C α h mu nu)
    (y : Hom C α h lam mu') : ofHom C α h mu nu x * ofHom C α h lam mu' y = 0 :=
  HomSum.mul_of_of_ne (RatFunc ℚ) (comp C α h) lam mu mu' nu hmu x y

/-- The idempotents are pairwise orthogonal: `1_lam 1_mu = δ 1_lam`. -/
theorem idem_mul_idem (lam mu : X) :
    idem C α h lam * idem C α h mu = if lam = mu then idem C α h lam else 0 := by
  by_cases hlm : lam = mu
  · subst hlm
    rw [if_pos rfl, idem, ofHom_mul_ofHom, one_comp]
  · rw [if_neg hlm]
    exact ofHom_mul_ofHom_of_ne C α h mu lam mu lam (fun e => hlm e.symm) _ _

/-- Left weights: for `x` in `1_mu U̇ 1_lam`, `1_nu x` is `x` when `nu = mu` and `0` otherwise. -/
theorem idem_mul_ofHom (lam mu nu : X) (x : Hom C α h lam mu) :
    idem C α h nu * ofHom C α h lam mu x = if mu = nu then ofHom C α h lam mu x else 0 := by
  by_cases hmn : mu = nu
  · subst hmn
    rw [if_pos rfl, idem, ofHom_mul_ofHom, one_comp]
  · rw [if_neg hmn]
    exact ofHom_mul_ofHom_of_ne C α h lam nu mu nu hmn _ _

/-- Right weights: for `x` in `1_mu U̇ 1_lam`, `x 1_nu` is `x` when `nu = lam` and `0`
otherwise. -/
theorem ofHom_mul_idem (lam mu nu : X) (x : Hom C α h lam mu) :
    ofHom C α h lam mu x * idem C α h nu = if lam = nu then ofHom C α h lam mu x else 0 := by
  by_cases hln : lam = nu
  · subst hln
    rw [if_pos rfl, idem, ofHom_mul_ofHom, comp_one]
  · rw [if_neg hln]
    exact ofHom_mul_ofHom_of_ne C α h nu lam nu mu (fun e => hln e.symm) _ _

/-- The weight spaces embed into the algebra. -/
theorem ofHom_injective (lam mu : X) : Function.Injective (ofHom C α h lam mu) :=
  DirectSum.of_injective (β := fun p : X × X => Hom C α h p.1 p.2) (lam, mu)

/-- The weight space `1_mu U̇ 1_lam` inside the algebra: for every `x` of `U̇`, the element
`1_mu x 1_lam` is the component of `x` in the summand `1_mu U̇ 1_lam`. -/
theorem idem_mul_mul_idem (x : Total C α h) (lam mu : X) :
    idem C α h mu * (x * idem C α h lam) = ofHom C α h lam mu (x (lam, mu)) := by
  induction x using DirectSum.induction_on with
  | zero => rw [zero_mul, mul_zero, DirectSum.zero_apply, map_zero]
  | add x y hx hy => rw [add_mul, mul_add, hx, hy, DirectSum.add_apply, map_add]
  | of p z =>
    obtain ⟨a, b⟩ := p
    have hz : DirectSum.of (fun p : X × X => Hom C α h p.1 p.2) (a, b) z = ofHom C α h a b z :=
      rfl
    rw [hz, ofHom_mul_idem]
    by_cases ha : a = lam
    · subst ha
      rw [if_pos rfl, idem_mul_ofHom]
      by_cases hb : b = mu
      · subst hb
        rw [if_pos rfl, ofHom_apply_same]
      · rw [if_neg hb, ofHom_apply_of_ne C α h a b a mu (fun e => hb (Prod.ext_iff.1 e).2),
          map_zero]
    · rw [if_neg ha, mul_zero, ofHom_apply_of_ne C α h a b lam mu
        (fun e => ha (Prod.ext_iff.1 e).1), map_zero]

/-- `1_(lam + α_i) E_i 1_lam = E_i 1_lam` and `E_i 1_lam 1_lam = E_i 1_lam` in the algebra
`U̇`. -/
theorem idem_mul_genE_mul_idem (i : I) (lam mu : X) (hw : lam + α i = mu) :
    idem C α h mu * genE C α h i lam mu hw = genE C α h i lam mu hw ∧
      genE C α h i lam mu hw * idem C α h lam = genE C α h i lam mu hw := by
  rw [genE, idem_mul_ofHom, ofHom_mul_idem, if_pos rfl, if_pos rfl]
  exact ⟨rfl, rfl⟩

/-- `1_(lam - α_i) F_i 1_lam = F_i 1_lam` and `F_i 1_lam 1_lam = F_i 1_lam` in the algebra
`U̇`. -/
theorem idem_mul_genF_mul_idem (i : I) (lam mu : X) (hw : lam - α i = mu) :
    idem C α h mu * genF C α h i lam mu hw = genF C α h i lam mu hw ∧
      genF C α h i lam mu hw * idem C α h lam = genF C α h i lam mu hw := by
  rw [genF, idem_mul_ofHom, ofHom_mul_idem, if_pos rfl, if_pos rfl]
  exact ⟨rfl, rfl⟩

omit [DecidableEq X] in
theorem comp_homE_homF_sub_comp_homF_homE (i : I) (lam mu nu : X) (hF : lam - α i = mu)
    (hE : mu + α i = lam) (hE' : lam + α i = nu) (hF' : nu - α i = lam) :
    comp C α h lam mu lam (homE C α h i mu lam hE) (homF C α h i lam mu hF) -
        comp C α h lam nu lam (homF C α h i nu lam hF') (homE C α h i lam nu hE') =
      (qInt (indeterminate ^ C.d i) (h i lam) : RatFunc ℚ) • one C α h lam := by
  have hw : lam + wtDiv α ([((1 : ℤˣ), i, 1)] ++ [((-1 : ℤˣ), i, 1)]) = lam := by
    rw [UdotOver.wtDiv_append, wtDiv_E, wtDiv_F]
    abel
  have hw' : lam + wtDiv α ([((-1 : ℤˣ), i, 1)] ++ [((1 : ℤˣ), i, 1)]) = lam := by
    rw [UdotOver.wtDiv_append, wtDiv_E, wtDiv_F]
    abel
  have e1 := UdotOver.comp_divWord C α h (RatFunc ℚ) indeterminate lam mu lam [(1, i, 1)]
    [(-1, i, 1)] ((congrArg (mu + ·) (wtDiv_E α i)).trans hE)
    (((congrArg (lam + ·) (wtDiv_F α i)).trans (sub_eq_add_neg lam (α i)).symm).trans hF) hw
  have e2 := UdotOver.comp_divWord C α h (RatFunc ℚ) indeterminate lam nu lam [(-1, i, 1)]
    [(1, i, 1)] (((congrArg (nu + ·) (wtDiv_F α i)).trans (sub_eq_add_neg nu (α i)).symm).trans hF')
    ((congrArg (lam + ·) (wtDiv_E α i)).trans hE') hw'
  exact (congrArg₂ (· - ·) e1 e2).trans
    (UdotOver.divWord_EF_sub_FE C α h (RatFunc ℚ) indeterminate i lam hw hw')

/-- The commutator relation in the algebra `U̇`: with `mu = lam - α_i` and `nu = lam + α_i`,
`(E_i 1_mu) (F_i 1_lam) - (F_i 1_nu) (E_i 1_lam) = [⟨h_i, lam⟩]_i 1_lam`, the quantum integer
taken at `q_i = q ^ d i`. -/
theorem genE_mul_genF_sub_genF_mul_genE (i : I) (lam mu nu : X) (hF : lam - α i = mu)
    (hE : mu + α i = lam) (hE' : lam + α i = nu) (hF' : nu - α i = lam) :
    genE C α h i mu lam hE * genF C α h i lam mu hF -
        genF C α h i nu lam hF' * genE C α h i lam nu hE' =
      (qInt (indeterminate ^ C.d i) (h i lam) : RatFunc ℚ) • idem C α h lam := by
  rw [genE, genF, genF, genE, ofHom_mul_ofHom, ofHom_mul_ofHom, idem, ← map_sub, ← map_smul,
    comp_homE_homF_sub_comp_homF_homE C α h i lam mu nu hF hE hE' hF']

omit [DecidableEq X] in
theorem hom_eq_zero_of_not_rootDatum (hα : ¬ ∀ i j, h i (α j) = C.cartan i j) (lam mu : X)
    (x : Hom C α h lam mu) : x = 0 := by
  obtain ⟨a, ha⟩ := UdotOver.mkFrom_surjective C α h (RatFunc ℚ) indeterminate lam x.1
  refine Subtype.ext (ha.symm.trans ?_)
  exact (UdotOver.mkFrom_eq_zero_iff C α h (RatFunc ℚ) indeterminate lam a).2
    (Submodule.subset_span (Or.inr hα))

/-- Outside root data, where `⟨h_i, α_j⟩ ≠ a_ij` for some `i`, `j`, the algebra `U̇` is zero. -/
theorem eq_zero_of_not_rootDatum (hα : ¬ ∀ i j, h i (α j) = C.cartan i j) (x : Total C α h) :
    x = 0 := by
  induction x using DirectSum.induction_on with
  | zero => rfl
  | add x y hx hy => rw [hx, hy, add_zero]
  | of p z => rw [hom_eq_zero_of_not_rootDatum C α h hα p.1 p.2 z, map_zero]

omit [DecidableEq X] in
theorem one_ne_zero_of_rootDatum (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X) :
    one C α h lam ≠ 0 := by
  obtain ⟨B, hB⟩ := Udot.exists_isLusztigForm C α h hα
  have hw : lam + UdotOver.wt α ([] : List (ℤˣ × I)) = lam := by
    rw [UdotOver.wt_nil, add_zero]
  have h1 := hB.one_one lam hw
  intro h0
  have h2 : Udot.wordClass C α h lam lam [] hw = one C α h lam :=
    Subtype.ext (congrArg (UdotOver.mkFrom C α h (RatFunc ℚ) Udot.indeterminate lam)
      (UdotOver.word_nil (RatFunc ℚ)))
  rw [h2, h0] at h1
  change B lam lam 0 0 = 1 at h1
  rw [map_zero] at h1
  exact zero_ne_one h1

/-- For a root datum, `⟨h_i, α_j⟩ = a_ij`, the idempotents `1_lam` of the algebra `U̇` are not
zero. -/
theorem idem_ne_zero_of_rootDatum (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X) :
    idem C α h lam ≠ 0 := fun h0 =>
  one_ne_zero_of_rootDatum C α h hα lam
    (ofHom_injective C α h lam lam (h0.trans (map_zero _).symm))

/-- `U̇` has no unit: for a root datum with infinitely many weights no element `e` of the
algebra satisfies `e x = x` for all `x`.  (A finite sum of homogeneous elements misses some
idempotent `1_lam`.) -/
theorem not_exists_left_unit [Infinite X] (hα : ∀ i j, h i (α j) = C.cartan i j) :
    ¬ ∃ e : Total C α h, ∀ x : Total C α h, e * x = x := by
  rintro ⟨e, he⟩
  classical
  obtain ⟨lam, hlam⟩ := Infinite.exists_notMem_finset ((DFinsupp.support e).image Prod.fst)
  have h0 : e (lam, lam) = 0 := by
    by_contra hne
    exact hlam (Finset.mem_image.2 ⟨(lam, lam), DFinsupp.mem_support_iff.2 hne, rfl⟩)
  have h1 := congrArg (fun x : Total C α h => x (lam, lam)) (he (idem C α h lam))
  have h2 : (e * idem C α h lam) (lam, lam) =
      comp C α h lam lam lam (e (lam, lam)) (one C α h lam) :=
    HomSum.mul_of_apply (RatFunc ℚ) (comp C α h) e lam lam (one C α h lam)
  simp only at h1
  rw [h2, h0, map_zero, LinearMap.zero_apply, idem, ofHom_apply_same] at h1
  exact one_ne_zero_of_rootDatum C α h hα lam h1.symm

/-- `U̇` has no right unit either, for a root datum with infinitely many weights. -/
theorem not_exists_right_unit [Infinite X] (hα : ∀ i j, h i (α j) = C.cartan i j) :
    ¬ ∃ e : Total C α h, ∀ x : Total C α h, x * e = x := by
  rintro ⟨e, he⟩
  classical
  obtain ⟨lam, hlam⟩ := Infinite.exists_notMem_finset ((DFinsupp.support e).image Prod.fst)
  have h0 : e (lam, lam) = 0 := by
    by_contra hne
    exact hlam (Finset.mem_image.2 ⟨(lam, lam), DFinsupp.mem_support_iff.2 hne, rfl⟩)
  have h1 := congrArg (fun x : Total C α h => x (lam, lam)) (he (idem C α h lam))
  have h2 : (idem C α h lam * e) (lam, lam) =
      comp C α h lam lam lam (one C α h lam) (e (lam, lam)) :=
    HomSum.of_mul_apply (RatFunc ℚ) (comp C α h) e lam lam (one C α h lam)
  simp only at h1
  rw [h2, h0, map_zero, idem, ofHom_apply_same] at h1
  exact one_ne_zero_of_rootDatum C α h hα lam h1.symm

end General

section RankOne

variable (C : CartanDatum (Fin 1))

/-- In rank one, `1_mu (E 1_lam) = E 1_lam` in the algebra `U̇`, where `mu = lam + 2`, and this
element is not zero. -/
theorem rankOne_idem_mul_genE (lam mu : ℤ) (hw : lam + 2 = mu) :
    idem C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) mu *
          genE C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 0 lam mu hw =
        genE C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 0 lam mu hw ∧
      genE C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 0 lam mu hw ≠ 0 := by
  refine ⟨(idem_mul_genE_mul_idem C _ _ 0 lam mu hw).1, fun h0 => ?_⟩
  have h1 := ofHom_injective C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam mu
    (h0.trans (map_zero _).symm)
  exact UdotOver.rankOne_divWord_E_ne_zero indeterminate C 1 lam mu
    ((congrArg (lam + ·) (wtDiv_E (fun _ : Fin 1 => (2 : ℤ)) 0)).trans hw) h1

/-- In rank one the product `(E 1_mu) (E 1_lam)` in the algebra `U̇` is not zero. -/
theorem rankOne_genE_mul_genE_ne_zero (lam mu nu : ℤ) (h1 : lam + 2 = mu) (h2 : mu + 2 = nu) :
    genE C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 0 mu nu h2 *
        genE C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 0 lam mu h1 ≠ 0 := by
  rw [genE, genE, ofHom_mul_ofHom]
  intro h0
  have h3 := ofHom_injective C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam nu
    (h0.trans (map_zero _).symm)
  have hw : lam + wtDiv (fun _ : Fin 1 => (2 : ℤ))
      (List.replicate 2 ((1 : ℤˣ), (0 : Fin 1), 1)) = nu := by
    rw [← h2, ← h1]
    simp [wtDiv]
    ring
  exact UdotOver.rankOne_divWord_E_ne_zero indeterminate C 2 lam nu hw
    ((UdotOver.comp_divWord C _ _ (RatFunc ℚ) indeterminate lam mu nu [(1, 0, 1)] [(1, 0, 1)]
      ((congrArg (mu + ·) (wtDiv_E (fun _ : Fin 1 => (2 : ℤ)) 0)).trans h2)
      ((congrArg (lam + ·) (wtDiv_E (fun _ : Fin 1 => (2 : ℤ)) 0)).trans h1) hw).symm.trans h3)

/-- The algebra `U̇(sl₂)` has no left unit and no right unit. -/
theorem rankOne_not_exists_unit :
    (¬ ∃ e : Total C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ), ∀ x, e * x = x) ∧
      ¬ ∃ e : Total C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ), ∀ x, x * e = x :=
  ⟨not_exists_left_unit C _ _ (UdotOver.rankOne_rootDatum C),
    not_exists_right_unit C _ _ (UdotOver.rankOne_rootDatum C)⟩

/-- The algebra `U̇(sl₂)` is not commutative: `(E 1_0) 1_0 = E 1_0` is not `1_0 (E 1_0) = 0`. -/
theorem rankOne_not_commutative :
    ¬ ∀ x y : Total C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ), x * y = y * x := by
  intro hc
  have h1 := hc (genE C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 0 0 2 rfl)
    (idem C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 0)
  rw [(idem_mul_genE_mul_idem C _ _ 0 0 2 rfl).2, genE, idem_mul_ofHom, if_neg (by decide)]
    at h1
  exact (rankOne_idem_mul_genE C 0 2 rfl).2 h1

end RankOne

section RankTwo

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] [DecidableEq X]
  (α : I → X) (h : I → X →+ ℤ)

/-- The class `E_w 1_lam` in the weight space `1_mu U̇ 1_lam` of a word `w` in the letters
`(1, i, 1) = E_i` and `(-1, i, 1) = F_i`, where `mu` is `lam` plus the weight of `w`. -/
noncomputable def homWord (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + wtDiv α w = mu) :
    Hom C α h lam mu :=
  UdotOver.divWord C α h (RatFunc ℚ) indeterminate w lam mu hw

/-- In the algebra `U̇` the product `(E_i 1_mu) (F_j 1_lam)`, with `mu = lam - α_j`, is the
class `E_i F_j 1_lam` of the two-letter word. -/
theorem genE_mul_genF (i j : I) (lam mu nu : X) (hj : lam - α j = mu) (hi : mu + α i = nu)
    (hw : lam + wtDiv α [((1 : ℤˣ), i, 1), ((-1 : ℤˣ), j, 1)] = nu) :
    genE C α h i mu nu hi * genF C α h j lam mu hj =
      ofHom C α h lam nu (homWord C α h [(1, i, 1), (-1, j, 1)] lam nu hw) :=
  lof_divWord_mul_lof_divWord C α h lam mu nu [(1, i, 1)] [(-1, j, 1)] _ _ hw

/-- In the algebra `U̇` the product `(F_j 1_mu) (E_i 1_lam)`, with `mu = lam + α_i`, is the
class `F_j E_i 1_lam` of the two-letter word. -/
theorem genF_mul_genE (i j : I) (lam mu nu : X) (hi : lam + α i = mu) (hj : mu - α j = nu)
    (hw : lam + wtDiv α [((-1 : ℤˣ), j, 1), ((1 : ℤˣ), i, 1)] = nu) :
    genF C α h j mu nu hj * genE C α h i lam mu hi =
      ofHom C α h lam nu (homWord C α h [(-1, j, 1), (1, i, 1)] lam nu hw) :=
  lof_divWord_mul_lof_divWord C α h lam mu nu [(-1, j, 1)] [(1, i, 1)] _ _ hw

/-- In the algebra `U̇` the product `(E_i 1_mu) (E_j 1_lam)`, with `mu = lam + α_j`, is the
class `E_i E_j 1_lam` of the two-letter word. -/
theorem genE_mul_genE (i j : I) (lam mu nu : X) (hj : lam + α j = mu) (hi : mu + α i = nu)
    (hw : lam + wtDiv α [((1 : ℤˣ), i, 1), ((1 : ℤˣ), j, 1)] = nu) :
    genE C α h i mu nu hi * genE C α h j lam mu hj =
      ofHom C α h lam nu (homWord C α h [(1, i, 1), (1, j, 1)] lam nu hw) :=
  lof_divWord_mul_lof_divWord C α h lam mu nu [(1, i, 1)] [(1, j, 1)] _ _ hw

/-- In the algebra `U̇` the product `(E_i 1_mu') (E_j 1_mu) (E_k 1_lam)` of three generators with
matching weights is the class `E_i E_j E_k 1_lam` of the three-letter word. -/
theorem genE_mul_genE_mul_genE (i j k : I) (lam mu mu' nu : X) (hk : lam + α k = mu)
    (hj : mu + α j = mu') (hi : mu' + α i = nu)
    (hw : lam + wtDiv α [((1 : ℤˣ), i, 1), ((1 : ℤˣ), j, 1), ((1 : ℤˣ), k, 1)] = nu) :
    genE C α h i mu' nu hi * (genE C α h j mu mu' hj * genE C α h k lam mu hk) =
      ofHom C α h lam nu (homWord C α h [(1, i, 1), (1, j, 1), (1, k, 1)] lam nu hw) := by
  have hw' : lam + wtDiv α [((1 : ℤˣ), j, 1), ((1 : ℤˣ), k, 1)] = mu' := by
    rw [← hj, ← hk]
    simp [wtDiv]
    abel
  rw [genE_mul_genE C α h j k lam mu mu' hk hj hw']
  exact lof_divWord_mul_lof_divWord C α h lam mu' nu [(1, i, 1)] [(1, j, 1), (1, k, 1)] _ _ hw

/-- In the algebra `U̇` the product `(F_i 1_mu') (F_j 1_mu) (F_k 1_lam)` of three generators with
matching weights is the class `F_i F_j F_k 1_lam` of the three-letter word. -/
theorem genF_mul_genF_mul_genF (i j k : I) (lam mu mu' nu : X) (hk : lam - α k = mu)
    (hj : mu - α j = mu') (hi : mu' - α i = nu)
    (hw : lam + wtDiv α [((-1 : ℤˣ), i, 1), ((-1 : ℤˣ), j, 1), ((-1 : ℤˣ), k, 1)] = nu) :
    genF C α h i mu' nu hi * (genF C α h j mu mu' hj * genF C α h k lam mu hk) =
      ofHom C α h lam nu (homWord C α h [(-1, i, 1), (-1, j, 1), (-1, k, 1)] lam nu hw) := by
  have hw' : lam + wtDiv α [((-1 : ℤˣ), j, 1), ((-1 : ℤˣ), k, 1)] = mu' := by
    rw [← hj, ← hk]
    simp [wtDiv]
    abel
  have e : genF C α h j mu mu' hj * genF C α h k lam mu hk =
      ofHom C α h lam mu' (homWord C α h [(-1, j, 1), (-1, k, 1)] lam mu' hw') :=
    lof_divWord_mul_lof_divWord C α h lam mu mu' [(-1, j, 1)] [(-1, k, 1)] _ _ hw'
  rw [e]
  exact lof_divWord_mul_lof_divWord C α h lam mu' nu [(-1, i, 1)] [(-1, j, 1), (-1, k, 1)] _ _ hw

/-- For `i ≠ j` the generators `E_i` and `F_j` commute in the algebra `U̇`:
`(E_i 1_mu) (F_j 1_lam) = (F_j 1_mu') (E_i 1_lam)`, where `mu = lam - α_j` and
`mu' = lam + α_i`. -/
theorem genE_mul_genF_eq_genF_mul_genE_of_ne {i j : I} (hij : i ≠ j) (lam mu mu' nu : X)
    (hF : lam - α j = mu) (hE : mu + α i = nu) (hE' : lam + α i = mu') (hF' : mu' - α j = nu) :
    genE C α h i mu nu hE * genF C α h j lam mu hF =
      genF C α h j mu' nu hF' * genE C α h i lam mu' hE' := by
  have hw : lam + wtDiv α [((1 : ℤˣ), i, 1), ((-1 : ℤˣ), j, 1)] = nu := by
    rw [← hE, ← hF]
    simp [wtDiv]
    abel
  have hw' : lam + wtDiv α [((-1 : ℤˣ), j, 1), ((1 : ℤˣ), i, 1)] = nu := by
    rw [← hF', ← hE']
    simp [wtDiv]
    abel
  rw [genE_mul_genF C α h i j lam mu nu hF hE hw, genF_mul_genE C α h i j lam mu' nu hE' hF' hw']
  exact congrArg (ofHom C α h lam nu)
    (UdotOver.divWord_EF_eq_FE C α h (RatFunc ℚ) indeterminate hij lam nu hw hw')

/-- The quantum Serre relation of exponent one in the algebra `U̇`: for `i ≠ j` with `a_ij = 0`
the generators commute, `(E_i 1_mu) (E_j 1_lam) = (E_j 1_mu') (E_i 1_lam)`, where
`mu = lam + α_j` and `mu' = lam + α_i`. -/
theorem genE_mul_genE_comm_of_cartan_eq_zero {i j : I} (hij : i ≠ j) (ha : C.cartan i j = 0)
    (lam mu mu' nu : X) (hj : lam + α j = mu) (hi : mu + α i = nu) (hi' : lam + α i = mu')
    (hj' : mu' + α j = nu) :
    genE C α h i mu nu hi * genE C α h j lam mu hj =
      genE C α h j mu' nu hj' * genE C α h i lam mu' hi' := by
  have hw : lam + wtDiv α [((1 : ℤˣ), i, 1), ((1 : ℤˣ), j, 1)] = nu := by
    rw [← hi, ← hj]
    simp [wtDiv]
    abel
  have hw' : lam + wtDiv α [((1 : ℤˣ), j, 1), ((1 : ℤˣ), i, 1)] = nu := by
    rw [← hj', ← hi']
    simp [wtDiv]
    abel
  rw [genE_mul_genE C α h i j lam mu nu hj hi hw, genE_mul_genE C α h j i lam mu' nu hi' hj' hw']
  exact congrArg (ofHom C α h lam nu)
    (UdotOver.divWord_comm_of_cartan_eq_zero C α h (RatFunc ℚ) indeterminate 1 hij ha lam nu
      hw hw')

/-- For a root datum and `i ≠ j` with `a_ij ≠ 0` the generators do not commute in the algebra
`U̇`: `(E_i 1_mu) (E_j 1_lam) ≠ (E_j 1_mu') (E_i 1_lam)`.  So the quantum Serre relation between
`E_i` and `E_j` has exponent one only when `a_ij = 0`. -/
theorem genE_mul_genE_ne_of_cartan_ne_zero (hα : ∀ i j, h i (α j) = C.cartan i j) {i j : I}
    (hij : i ≠ j) (ha : C.cartan i j ≠ 0) (lam mu mu' nu : X) (hj : lam + α j = mu)
    (hi : mu + α i = nu) (hi' : lam + α i = mu') (hj' : mu' + α j = nu) :
    genE C α h i mu nu hi * genE C α h j lam mu hj ≠
      genE C α h j mu' nu hj' * genE C α h i lam mu' hi' := by
  have hw : lam + wtDiv α [((1 : ℤˣ), i, 1), ((1 : ℤˣ), j, 1)] = nu := by
    rw [← hi, ← hj]
    simp [wtDiv]
    abel
  have hw' : lam + wtDiv α [((1 : ℤˣ), j, 1), ((1 : ℤˣ), i, 1)] = nu := by
    rw [← hj', ← hi']
    simp [wtDiv]
    abel
  rw [genE_mul_genE C α h i j lam mu nu hj hi hw, genE_mul_genE C α h j i lam mu' nu hi' hj' hw']
  exact fun heq => divWord_EE_ne C α h hα hij ha lam nu hw hw' (ofHom_injective C α h lam nu heq)

/-- The quantum Serre relation of exponent two in the algebra `U̇`: for `i ≠ j` with `a_ij = -1`,
`E_i E_i E_j 1_lam - [2]_i E_i E_j E_i 1_lam + E_j E_i E_i 1_lam = 0` as an identity between
products of three generators, with the quantum integer `[2]_i = q_i + q_i⁻¹` taken at
`q_i = q ^ d i`. -/
theorem genE_serre_two {i j : I} (hij : i ≠ j) (ha : C.cartan i j = -1)
    (lam a b c d e nu : X) (hj : lam + α j = a) (hi : lam + α i = b) (hai : a + α i = c)
    (hbj : b + α j = d) (hbi : b + α i = e) (hci : c + α i = nu) (hdi : d + α i = nu)
    (hej : e + α j = nu) :
    genE C α h i c nu hci * (genE C α h i a c hai * genE C α h j lam a hj) -
        (qInt (indeterminate ^ C.d i) 2 : RatFunc ℚ) •
          (genE C α h i d nu hdi * (genE C α h j b d hbj * genE C α h i lam b hi)) +
      genE C α h j e nu hej * (genE C α h i b e hbi * genE C α h i lam b hi) = 0 := by
  have h₁ : lam + wtDiv α [((1 : ℤˣ), i, 1), ((1 : ℤˣ), i, 1), ((1 : ℤˣ), j, 1)] = nu := by
    rw [← hci, ← hai, ← hj]
    simp [wtDiv]
    abel
  have h₂ : lam + wtDiv α [((1 : ℤˣ), i, 1), ((1 : ℤˣ), j, 1), ((1 : ℤˣ), i, 1)] = nu := by
    rw [← hdi, ← hbj, ← hi]
    simp [wtDiv]
    abel
  have h₃ : lam + wtDiv α [((1 : ℤˣ), j, 1), ((1 : ℤˣ), i, 1), ((1 : ℤˣ), i, 1)] = nu := by
    rw [← hej, ← hbi, ← hi]
    simp [wtDiv]
    abel
  rw [genE_mul_genE_mul_genE C α h i i j lam a c nu hj hai hci h₁,
    genE_mul_genE_mul_genE C α h i j i lam b d nu hi hbj hdi h₂,
    genE_mul_genE_mul_genE C α h j i i lam b e nu hi hbi hej h₃, ← map_smul, ← map_sub,
    ← map_add]
  exact (congrArg (ofHom C α h lam nu) (UdotOver.divWord_serre_two C α h (RatFunc ℚ) indeterminate
    1 hij ha lam nu h₁ h₂ h₃)).trans (map_zero _)

/-- The quantum Serre relation of exponent two for the `F`s in the algebra `U̇`: for `i ≠ j` with
`a_ij = -1`, `F_i F_i F_j 1_lam - [2]_i F_i F_j F_i 1_lam + F_j F_i F_i 1_lam = 0` as an identity
between products of three generators, with `[2]_i = q_i + q_i⁻¹` taken at `q_i = q ^ d i`. -/
theorem genF_serre_two {i j : I} (hij : i ≠ j) (ha : C.cartan i j = -1)
    (lam a b c d e nu : X) (hj : lam - α j = a) (hi : lam - α i = b) (hai : a - α i = c)
    (hbj : b - α j = d) (hbi : b - α i = e) (hci : c - α i = nu) (hdi : d - α i = nu)
    (hej : e - α j = nu) :
    genF C α h i c nu hci * (genF C α h i a c hai * genF C α h j lam a hj) -
        (qInt (indeterminate ^ C.d i) 2 : RatFunc ℚ) •
          (genF C α h i d nu hdi * (genF C α h j b d hbj * genF C α h i lam b hi)) +
      genF C α h j e nu hej * (genF C α h i b e hbi * genF C α h i lam b hi) = 0 := by
  have h₁ : lam + wtDiv α [((-1 : ℤˣ), i, 1), ((-1 : ℤˣ), i, 1), ((-1 : ℤˣ), j, 1)] = nu := by
    rw [← hci, ← hai, ← hj]
    simp [wtDiv]
    abel
  have h₂ : lam + wtDiv α [((-1 : ℤˣ), i, 1), ((-1 : ℤˣ), j, 1), ((-1 : ℤˣ), i, 1)] = nu := by
    rw [← hdi, ← hbj, ← hi]
    simp [wtDiv]
    abel
  have h₃ : lam + wtDiv α [((-1 : ℤˣ), j, 1), ((-1 : ℤˣ), i, 1), ((-1 : ℤˣ), i, 1)] = nu := by
    rw [← hej, ← hbi, ← hi]
    simp [wtDiv]
    abel
  rw [genF_mul_genF_mul_genF C α h i i j lam a c nu hj hai hci h₁,
    genF_mul_genF_mul_genF C α h i j i lam b d nu hi hbj hdi h₂,
    genF_mul_genF_mul_genF C α h j i i lam b e nu hi hbi hej h₃, ← map_smul, ← map_sub,
    ← map_add]
  exact (congrArg (ofHom C α h lam nu) (UdotOver.divWord_serre_two C α h (RatFunc ℚ) indeterminate
    (-1) hij ha lam nu h₁ h₂ h₃)).trans (map_zero _)

/-- For a root datum and `i ≠ j` the product `(E_i 1) (E_j 1) (E_i 1_lam)` of three generators
is not zero in the algebra `U̇`. -/
theorem genE_mul_genE_mul_genE_ne_zero (hα : ∀ i j, h i (α j) = C.cartan i j) {i j : I}
    (hij : i ≠ j) (lam b d nu : X) (hi : lam + α i = b) (hbj : b + α j = d)
    (hdi : d + α i = nu) :
    genE C α h i d nu hdi * (genE C α h j b d hbj * genE C α h i lam b hi) ≠ 0 := by
  have h₂ : lam + wtDiv α [((1 : ℤˣ), i, 1), ((1 : ℤˣ), j, 1), ((1 : ℤˣ), i, 1)] = nu := by
    rw [← hdi, ← hbj, ← hi]
    simp [wtDiv]
    abel
  rw [genE_mul_genE_mul_genE C α h i j i lam b d nu hi hbj hdi h₂]
  exact fun h0 => divWord_iji_ne_zero C α h hα hij lam nu h₂
    (ofHom_injective C α h lam nu (h0.trans (map_zero _).symm))

/-- The coefficient of the quantum Serre relation is determined: for a root datum and `i ≠ j`
with `a_ij = -1`, the relation
`E_i E_i E_j 1_lam - c E_i E_j E_i 1_lam + E_j E_i E_i 1_lam = 0` between products of three
generators of the algebra `U̇` holds for the scalar `c` of `ℚ(q)` exactly when
`c = [2]_i = q_i + q_i⁻¹`, where `q_i = q ^ d i`. -/
theorem genE_serre_two_iff (hα : ∀ i j, h i (α j) = C.cartan i j) {i j : I} (hij : i ≠ j)
    (ha : C.cartan i j = -1) (t : RatFunc ℚ) (lam a b c d e nu : X) (hj : lam + α j = a)
    (hi : lam + α i = b) (hai : a + α i = c) (hbj : b + α j = d) (hbi : b + α i = e)
    (hci : c + α i = nu) (hdi : d + α i = nu) (hej : e + α j = nu) :
    genE C α h i c nu hci * (genE C α h i a c hai * genE C α h j lam a hj) -
          t • (genE C α h i d nu hdi * (genE C α h j b d hbj * genE C α h i lam b hi)) +
        genE C α h j e nu hej * (genE C α h i b e hbi * genE C α h i lam b hi) = 0 ↔
      t = qInt (indeterminate ^ C.d i) 2 := by
  have key := genE_serre_two C α h hij ha lam a b c d e nu hj hi hai hbj hbi hci hdi hej
  constructor
  · intro h0
    have h1 : ((qInt (indeterminate ^ C.d i) 2 : RatFunc ℚ) - t) •
        (genE C α h i d nu hdi * (genE C α h j b d hbj * genE C α h i lam b hi)) = 0 := by
      rw [sub_smul, ← sub_eq_zero.2 (h0.trans key.symm)]
      abel
    rcases smul_eq_zero.1 h1 with h2 | h2
    · exact (sub_eq_zero.1 h2).symm
    · exact absurd h2 (genE_mul_genE_mul_genE_ne_zero C α h hα hij lam b d nu hi hbj hdi)
  · rintro rfl
    exact key

/-- The left side `E_i E_i E_j 1_lam - t E_i E_j E_i 1_lam + E_j E_i E_i 1_lam` of the quantum
Serre relation of exponent two with coefficient `t`, as a combination of products of three
generators of the algebra `U̇`. -/
noncomputable def serreTwo (i j : I) (t : RatFunc ℚ) (lam : X) : Total C α h :=
  genE C α h i (lam + α j + α i) (lam + α j + α i + α i) rfl *
      (genE C α h i (lam + α j) (lam + α j + α i) rfl * genE C α h j lam (lam + α j) rfl) -
    t • (genE C α h i (lam + α i + α j) (lam + α i + α j + α i) rfl *
      (genE C α h j (lam + α i) (lam + α i + α j) rfl * genE C α h i lam (lam + α i) rfl)) +
    genE C α h j (lam + α i + α i) (lam + α i + α i + α j) rfl *
      (genE C α h i (lam + α i) (lam + α i + α i) rfl * genE C α h i lam (lam + α i) rfl)

theorem genE_congr (i : I) (lam mu mu' : X) (hw : lam + α i = mu) (hmu : mu = mu') :
    genE C α h i lam mu hw = genE C α h i lam mu' (hw.trans hmu) := by
  subst hmu
  rfl

/-- For a root datum and `i ≠ j` with `a_ij = -1`, the combination
`E_i E_i E_j 1_lam - t E_i E_j E_i 1_lam + E_j E_i E_i 1_lam` vanishes in the algebra `U̇`
exactly when `t = [2]_i = q_i + q_i⁻¹`, where `q_i = q ^ d i`. -/
theorem serreTwo_eq_zero_iff (hα : ∀ i j, h i (α j) = C.cartan i j) {i j : I} (hij : i ≠ j)
    (ha : C.cartan i j = -1) (t : RatFunc ℚ) (lam : X) :
    serreTwo C α h i j t lam = 0 ↔ t = qInt (indeterminate ^ C.d i) 2 := by
  have e₂ : lam + α i + α j + α i = lam + α j + α i + α i := by abel
  have e₃ : lam + α i + α i + α j = lam + α j + α i + α i := by abel
  rw [← genE_serre_two_iff C α h hα hij ha t lam (lam + α j) (lam + α i) (lam + α j + α i)
    (lam + α i + α j) (lam + α i + α i) (lam + α j + α i + α i) rfl rfl rfl rfl rfl rfl e₂ e₃,
    serreTwo, genE_congr C α h i (lam + α i + α j) _ _ rfl e₂,
    genE_congr C α h j (lam + α i + α i) _ _ rfl e₃]

/-- For a root datum and `i ≠ j` with `a_ij` neither `0` nor `-1`, the combination
`E_i E_i E_j 1_lam - t E_i E_j E_i 1_lam + E_j E_i E_i 1_lam` is not zero in the algebra `U̇`,
whatever the scalar `t`.  So the quantum Serre relation between `E_i` and `E_j` has exponent two
only when `a_ij = -1`. -/
theorem serreTwo_ne_zero (hα : ∀ i j, h i (α j) = C.cartan i j) {i j : I} (hij : i ≠ j)
    (h0 : C.cartan i j ≠ 0) (h1 : C.cartan i j ≠ -1) (t : RatFunc ℚ) (lam : X) :
    serreTwo C α h i j t lam ≠ 0 := by
  have e₂ : lam + α i + α j + α i = lam + α j + α i + α i := by abel
  have e₃ : lam + α i + α i + α j = lam + α j + α i + α i := by abel
  have h₁ : lam + wtDiv α [((1 : ℤˣ), i, 1), ((1 : ℤˣ), i, 1), ((1 : ℤˣ), j, 1)] =
      lam + α j + α i + α i := by
    simp [wtDiv]
    abel
  have h₂ : lam + wtDiv α [((1 : ℤˣ), i, 1), ((1 : ℤˣ), j, 1), ((1 : ℤˣ), i, 1)] =
      lam + α j + α i + α i := by
    simp [wtDiv]
    abel
  have h₃ : lam + wtDiv α [((1 : ℤˣ), j, 1), ((1 : ℤˣ), i, 1), ((1 : ℤˣ), i, 1)] =
      lam + α j + α i + α i := by
    simp [wtDiv]
    abel
  rw [serreTwo, genE_congr C α h i (lam + α i + α j) _ _ rfl e₂,
    genE_congr C α h j (lam + α i + α i) _ _ rfl e₃,
    genE_mul_genE_mul_genE C α h i i j lam _ _ _ rfl rfl rfl h₁,
    genE_mul_genE_mul_genE C α h i j i lam _ _ _ rfl rfl _ h₂,
    genE_mul_genE_mul_genE C α h j i i lam _ _ _ rfl rfl _ h₃, ← map_smul, ← map_sub, ← map_add]
  exact fun hz => divWord_serre_two_ne_zero C α h hα hij h0 h1 t lam _ h₁ h₂ h₃
    (ofHom_injective C α h lam _ (hz.trans (map_zero _).symm))

end RankTwo

section RankTwoNumerals

/-- The simple roots of the root data on two indices used in the tests with numerals: the weights
are `ℤ²`, a weight being given by its values on the two simple coroots, and the simple root
`α_j` is the `j`-th column `(a_0j, a_1j)` of the Cartan matrix. -/
def columnRoot (C : CartanDatum (Fin 2)) : Fin 2 → Fin 2 → ℤ := fun j i => C.cartan i j

/-- The simple coroots of these root data: the two coordinates of `ℤ²`. -/
def coordCoroot : Fin 2 → (Fin 2 → ℤ) →+ ℤ := fun i => Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) i

/-- With the column roots and the coordinate coroots, `⟨h_i, α_j⟩ = a_ij`: a root datum. -/
theorem coordCoroot_columnRoot (C : CartanDatum (Fin 2)) (i j : Fin 2) :
    coordCoroot i (columnRoot C j) = C.cartan i j :=
  rfl

/-- In type `A₂` (the algebra `U̇(𝔰𝔩₃)`, weights `ℤ²` given by their values on the simple
coroots), `E_1 E_1 E_2 1_lam - t E_1 E_2 E_1 1_lam + E_2 E_1 E_1 1_lam = 0` holds exactly for
`t = q + q⁻¹`. -/
theorem typeA2_serreTwo_eq_zero_iff (t : RatFunc ℚ) (lam : Fin 2 → ℤ) :
    serreTwo (CartanDatum.typeA 2) (columnRoot (CartanDatum.typeA 2)) coordCoroot 0 1 t lam = 0 ↔
      t = RatFunc.X + RatFunc.X⁻¹ := by
  rw [serreTwo_eq_zero_iff (CartanDatum.typeA 2) (columnRoot (CartanDatum.typeA 2)) coordCoroot
    (coordCoroot_columnRoot _) (i := 0) (j := 1) (by decide) (by decide) t lam, qInt_two]
  have hd : (CartanDatum.typeA 2).d 0 = 1 := rfl
  rw [hd, pow_one]
  rfl

/-- In type `B₂`, where the second simple root is long, with symmetrizer `2`, and `a_21 = -1`:
`E_2 E_2 E_1 1_lam - t E_2 E_1 E_2 1_lam + E_1 E_2 E_2 1_lam = 0` holds exactly for
`t = q² + q⁻²`, the quantum integer `[2]` at `q_2 = q²`. -/
theorem typeB2_serreTwo_long_eq_zero_iff (t : RatFunc ℚ) (lam : Fin 2 → ℤ) :
    serreTwo CartanDatum.typeB2 (columnRoot CartanDatum.typeB2) coordCoroot 1 0 t lam = 0 ↔
      t = RatFunc.X ^ 2 + (RatFunc.X ^ 2)⁻¹ := by
  rw [serreTwo_eq_zero_iff CartanDatum.typeB2 (columnRoot CartanDatum.typeB2) coordCoroot
    (coordCoroot_columnRoot _) (i := 1) (j := 0) (by decide) (by decide) t lam, qInt_two]
  have hd : CartanDatum.typeB2.d 1 = 2 := rfl
  rw [hd, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  rfl

/-- In type `B₂`, where the first simple root is short and `a_12 = -2`, no relation
`E_1 E_1 E_2 1_lam - t E_1 E_2 E_1 1_lam + E_2 E_1 E_1 1_lam = 0` holds in the algebra `U̇`: there
the quantum Serre relation has exponent three, not two. -/
theorem typeB2_serreTwo_short_ne_zero (t : RatFunc ℚ) (lam : Fin 2 → ℤ) :
    serreTwo CartanDatum.typeB2 (columnRoot CartanDatum.typeB2) coordCoroot 0 1 t lam ≠ 0 :=
  serreTwo_ne_zero CartanDatum.typeB2 (columnRoot CartanDatum.typeB2) coordCoroot
    (coordCoroot_columnRoot _) (i := 0) (j := 1) (by decide) (by decide) (by decide) t lam

end RankTwoNumerals

section Sl2

open UdotSl2 (root coroot)

variable (C : CartanDatum (Fin 1)) (hd : C.d 0 = 1)

/-- The map from the algebra `U̇` of the rank one datum with symmetrizer `1` (weights `ℤ`, simple
root `2`, simple coroot the identity) to the idempotented form `QuantumGroup.Sl2Dot.Udot` of
quantum `sl₂`, which is cut out of `U_q(sl₂)` with idempotents adjoined: on the weight space
`1_mu U̇ 1_lam` it sends the class of a word in `E`, `F` to the product of the same letters
followed by the idempotent `1_lam`. -/
noncomputable def toSl2 : Total C root coroot →ₗ[RatFunc ℚ] Sl2Dot.Udot :=
  DirectSum.toModule (RatFunc ℚ) (ℤ × ℤ) Sl2Dot.Udot fun p => UdotSl2.toUdot C hd p.1 p.2

theorem toSl2_ofHom (lam mu : ℤ) (x : Hom C root coroot lam mu) :
    toSl2 C hd (ofHom C root coroot lam mu x) = UdotSl2.toUdot C hd lam mu x :=
  DirectSum.toModule_lof (M := fun p : ℤ × ℤ => Hom C root coroot p.1 p.2) (RatFunc ℚ)
    (φ := fun p : ℤ × ℤ => UdotSl2.toUdot C hd p.1 p.2) (lam, mu) x

theorem toUdot_mul_toUdot_of_ne (lam mu mu' nu : ℤ) (hmu : mu' ≠ mu)
    (x : Hom C root coroot mu nu) (y : Hom C root coroot lam mu') :
    UdotSl2.toUdot C hd mu nu x * UdotSl2.toUdot C hd lam mu' y = 0 := by
  apply Subtype.ext
  change UdotSl2.fromMap C hd mu x.1 * UdotSl2.fromMap C hd lam y.1 = 0
  obtain ⟨r, hr⟩ := UdotOver.mkFrom_surjective C root coroot (RatFunc ℚ) indeterminate mu x.1
  have hx : UdotSl2.fromMap C hd mu x.1 * Sl2Dot.idem mu = UdotSl2.fromMap C hd mu x.1 := by
    rw [← hr, UdotSl2.fromMap_mkFrom, mul_assoc, Sl2Dot.idem_mul_idem]
  rw [← hx, ← UdotSl2.idem_mul_fromMap C hd lam mu' y.2, mul_assoc,
    ← mul_assoc (Sl2Dot.idem mu), Sl2Dot.rels.p_mul_p, if_neg (fun e => hmu e.symm), zero_mul,
    mul_zero]

/-- The map to `U̇(sl₂)` is multiplicative: the algebra assembled from the weight spaces has the
product of the idempotented form cut out of `U_q(sl₂)` with idempotents adjoined. -/
theorem toSl2_mul (x y : Total C root coroot) :
    toSl2 C hd (x * y) = toSl2 C hd x * toSl2 C hd y := by
  induction x using DirectSum.induction_on with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add, add_mul]
  | of p a =>
    induction y using DirectSum.induction_on with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add, mul_add]
    | of p' b =>
      obtain ⟨mu, nu⟩ := p
      obtain ⟨lam, mu'⟩ := p'
      change toSl2 C hd (ofHom C root coroot mu nu a * ofHom C root coroot lam mu' b) =
        toSl2 C hd (ofHom C root coroot mu nu a) * toSl2 C hd (ofHom C root coroot lam mu' b)
      by_cases hm : mu' = mu
      · subst hm
        rw [ofHom_mul_ofHom, toSl2_ofHom, toSl2_ofHom, toSl2_ofHom]
        exact UdotSl2.toUdot_comp C hd lam mu' nu a b
      · rw [ofHom_mul_ofHom_of_ne C root coroot lam mu mu' nu hm, map_zero, toSl2_ofHom,
          toSl2_ofHom, toUdot_mul_toUdot_of_ne C hd lam mu mu' nu hm]

/-- The map to `U̇(sl₂)` sends the idempotent `1_lam` to the idempotent `1_lam`. -/
theorem incl_toSl2_idem (lam : ℤ) :
    Sl2Dot.Udot.incl (toSl2 C hd (idem C root coroot lam)) = Sl2Dot.idem lam := by
  rw [idem, toSl2_ofHom]
  exact UdotSl2.incl_toUdot_one C hd lam

/-- The map to `U̇(sl₂)` sends `E 1_lam` to `E 1_lam`. -/
theorem incl_toSl2_genE (lam mu : ℤ) (hw : lam + 2 = mu) :
    Sl2Dot.Udot.incl (toSl2 C hd (genE C root coroot 0 lam mu hw)) =
      Sl2Dot.E * Sl2Dot.idem lam := by
  rw [genE, toSl2_ofHom]
  exact (UdotSl2.incl_toUdot_divWord_E C hd 1 lam mu
    ((congrArg (lam + ·) (wtDiv_E root 0)).trans hw)).trans
    (congrArg (· * Sl2Dot.idem lam) (Sl2Dot.divPow_one Sl2Dot.E))

/-- The map to `U̇(sl₂)` sends `F 1_lam` to `F 1_lam`. -/
theorem incl_toSl2_genF (lam mu : ℤ) (hw : lam - 2 = mu) :
    Sl2Dot.Udot.incl (toSl2 C hd (genF C root coroot 0 lam mu hw)) =
      Sl2Dot.F * Sl2Dot.idem lam := by
  rw [genF, toSl2_ofHom]
  exact (UdotSl2.incl_toUdot_divWord_F C hd 1 lam mu
    (((congrArg (lam + ·) (wtDiv_F root 0)).trans (sub_eq_add_neg lam (root 0)).symm).trans
      hw)).trans
    (congrArg (· * Sl2Dot.idem lam) (Sl2Dot.divPow_one Sl2Dot.F))

/-- In rank one the algebra assembled from the weight spaces is the idempotented form cut out of
`U_q(sl₂)` with idempotents adjoined: the map to `U̇(sl₂)` is bijective and multiplicative, and it
sends `1_lam`, `E 1_lam` and `F 1_lam` to the elements of the same names. -/
theorem toSl2_isomorphism :
    Function.Bijective (toSl2 C hd) ∧
      (∀ x y : Total C root coroot, toSl2 C hd (x * y) = toSl2 C hd x * toSl2 C hd y) ∧
      (∀ lam : ℤ, Sl2Dot.Udot.incl (toSl2 C hd (idem C root coroot lam)) = Sl2Dot.idem lam) ∧
      (∀ (lam mu : ℤ) (hw : lam + 2 = mu),
        Sl2Dot.Udot.incl (toSl2 C hd (genE C root coroot 0 lam mu hw)) =
          Sl2Dot.E * Sl2Dot.idem lam) ∧
      ∀ (lam mu : ℤ) (hw : lam - 2 = mu),
        Sl2Dot.Udot.incl (toSl2 C hd (genF C root coroot 0 lam mu hw)) =
          Sl2Dot.F * Sl2Dot.idem lam :=
  ⟨⟨UdotSl2.totalMap_injective C hd, UdotSl2.totalMap_surjective C hd⟩, toSl2_mul C hd,
    incl_toSl2_idem C hd, incl_toSl2_genE C hd, incl_toSl2_genF C hd⟩

end Sl2

end Udot

end QuantumGroup
