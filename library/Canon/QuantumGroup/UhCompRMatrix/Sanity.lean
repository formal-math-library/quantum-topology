/-
Tests for the universal R-matrix of the h-adic quantum group of an invariant inner product.
-/
import Canon.QuantumGroup.UhCompRMatrix
import Canon.Lemmas.QuantumGroup.UhComp.RMatrix
import Canon.Lemmas.QuantumGroup.RMatrix.OppositeForm
import Canon.Lemmas.QuantumGroup.RMatrix.WordIndependence
import Canon.Lemmas.QuantumGroup.UhComp.RMatrixExample
import Canon.Lemmas.QuantumGroup.UhComp.RMatrixRankOne
import Canon.Lemmas.QuantumGroup.UhComp.RMatrixLongest
import Canon.Lemmas.QuantumGroup.UhComp.RMatrixOpExplicit
import Canon.Lemmas.QuantumGroup.UhComp.RMatrixDiagonal
import Canon.Lemmas.QuantumGroup.UhComp.ClassMapModH
import Canon.Lemmas.QuantumGroup.UhComp.FormOfScale
import Canon.Lemmas.QuantumGroup.RootVectorValues
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.RootSystem.RankOneWord
import Canon.Lemmas.RootSystem.SmallRank
import Canon.Lemmas.RootSystem.CartanDet
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Lemmas.QuantumGroup.UhComp.RMatrixHopf
import Canon.Lemmas.QuantumGroup.UhComp.RMatrixRibbon
import Canon.Lemmas.QuantumGroup.RMatrix.RankOneMirror

/-!
# Tests for the universal R-matrix of `UhComp`

Throughout, `B` is an invariant inner product on the simple roots of the Cartan datum `C`, a
symmetric matrix with `2 B i j = B i i * a i j` and `B i i` invertible, and
`t = C.formConstant k B` is the family of its constants on the components of the Dynkin diagram,
`t κ = B i i / (4 d_i)` for the nodes `i` of `κ`; `t_i` is the member of the component of the
node `i`.  `R` is
the universal R-matrix `UhComp.rMatrixOp k C B hC w hw` of `UhComp k C B` along a
reduced word `w` of the longest element of the Weyl group.  The product that defines `R` is
`UhComp.rMatrixOp.ofSeries k C t hC w`, for any family `t` of power series and any word `w`.
The form with prescribed constants `c κ`, units of `k`, is
`CartanDatum.formOfScale k C c`, `B i j = 2 c_κ d_i a_ij`.

## `QuantumGroup.UhComp.rMatrixOp`

* The class maps, along which the R-matrices of the components are carried to the algebra: the
  class map of a component keeps the generators of its nodes and sends those of the other
  nodes to `0` (and their `K_i` to `1`), the images of two different components commute, and
  the class maps are compatible with the coproducts.
* The product over the components may be taken in any order: `R` is the product along every
  list of all components without repetitions.
* One constant: for a form with the same constant `s` on all components, `B i i = 4 s d_i`,
  `R` is the element `D Θ⁻¹` of Habiro and Lê, `UhB.rMatrixOp`, at the constant series `s`;
  such a form exists for every unit `s`, it is `B i j = 2 s d_i a_ij`, and for `s = 1/2` it is
  their inner product `d_i a_ij`.  For a connected Dynkin diagram `R` is the image of their
  element under the class map.
* `R` is invertible, it is `1` modulo `h`, and it is `1` for the Cartan datum without nodes.
* The theorem of Drinfeld and Jimbo for an invariant form: over a field of characteristic zero
  `R` is a universal R-matrix for the coproduct of `UhComp k C B`; in particular
  `R Δ(x) = Δᵒᵖ(x) R`.
* The reduced word of the longest element is a harmless choice: `R` is the same along any two
  of them, and in rank one there is one such word only.
* Rank one, over `ℚ`, for the form with `(α, α) = 4 d`, whose constant is `1`: `R` is not
  symmetric (`R₂₁ ≠ R`), it is not the product `R̃ R̊` of the other normalisation, not its
  diagonal part `D` alone and not the factor `Θ⁻¹` alone; in the vector representation its
  entry at the highest weight vector is `e^{d h / 2}`, its entry along `E ⊗ F` is `0` and its
  entry along `F ⊗ E` is `2 d h + ⋯`.
* Type `A₁ × A₁`, where the form has two independent square lengths: in the tensor square of
  the representation on `k⟦X⟧² ⊗ k⟦X⟧²` in which the two vertices act on the two factors, the
  linear terms of the entries of `F_0 ⊗ E_0`, `F_1 ⊗ E_1` of `R` are `(α_0, α_0) / 2`,
  `(α_1, α_1) / 2`, the entry of `E_0 ⊗ F_0` vanishes, and the two square lengths may be
  prescribed independently.
* Finite type proved: in the types `A₁`, `A₂`, `A₁ × A₁`, with the inner product of Habiro and
  Lê for the first two and two independent square lengths for the third, `R` is a universal
  R-matrix, over every commutative `ℚ`-algebra; in `A₂` it is the same along `[0, 1, 0]` and
  `[1, 0, 1]`.
* `(S ⊗̂ S) R = R` in every finite type.
* For `U_h(𝔰𝔩₂)`: formula (68) in the form `R = D (ι ⊗̂ ι) Θ` for the bar involution `ι`, the
  mirror identity (76) `(φ ⊗̂ φ) R = (R⁻¹)₂₁`, and the ribbon element `∑ S(R₁) K⁻¹ R₂`, `K⁻¹`
  being `K_{-2ρ}`.

## `QuantumGroup.UhComp.rMatrixOp.ofSeries`

* The diagonal part has every node at the series of its component: along the empty word the
  product is `D = exp (h • ∑_{i,j} t_i d_i c_ij d_j • H_i ⊗̂ H_j)`; `D` is symmetric, `D₂₁ = D`,
  and satisfies formula (70) of Habiro and Lê on the generators:
  `D (E_i ⊗̂ 1) = (E_i ⊗̂ K_i) D` and `D (F_i ⊗̂ 1) = (F_i ⊗̂ K_i⁻¹) D`.
* The explicit formula: along a word `w` the product is `D Θ⁻¹` with
  `Θ⁻¹ = ∏_r exp_{v_r⁻²} ((v_r - v_r⁻¹) • F_r ⊗̂ E_r)`, the product from the first position of
  `w` to the last, where `v_r = e^{d_i t_i h}` for the letter `i` at `r` and `E_r`, `F_r` are
  the root vectors of `w`; along the one-letter word `[i]` the second factor is
  `exp_{v_i⁻²} ((v_i - v_i⁻¹) • F_i ⊗̂ E_i)`.
* Type `A₁ × A₁`, two series `t₀`, `t₁`: in the representation above the product along the
  word `[0, 1]`, a reduced word of the longest element, is the product over the vertices of
  `exp ((h t_i / 2) • H_i ⊗ H_i) (1 + (v_i - v_i⁻¹) • F_i ⊗ E_i)`, `v_i = e^{t_i h}`; the entry
  of `F_0 ⊗ E_0` is `e^{-t₀ h / 2} (v₀ - v₀⁻¹) e^{t₁ h / 2}`, and the diagonal entry at
  `(e₀ ⊗ e₀) ⊗ (e₀ ⊗ e₀)` is `e^{t₀ h / 2} e^{t₁ h / 2}`.
-/

namespace QuantumGroup

namespace UhComp.ofSeries

namespace RMatrixSanity

open PowerSeries

section ClassMap

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : C.Component → k⟦X⟧)

/-- **The class maps on the generators.**  The class map of a component `κ`, from
`UhB k C (t κ)` to `UhComp.ofSeries k C t`, keeps the generators `E_i`, `F_i`, `H_i` of the nodes
`i` of `κ` and sends those of the other nodes to `0`. -/
theorem classMap_generators (κ : C.Component) (i : I) [Decidable (C.component i = κ)] :
    classMap k C t κ (UhB.E k C (t κ) i) = (if C.component i = κ then E k C t i else 0) ∧
      classMap k C t κ (UhB.F k C (t κ) i) = (if C.component i = κ then F k C t i else 0) ∧
      classMap k C t κ (UhB.H k C (t κ) i) = (if C.component i = κ then H k C t i else 0) :=
  ⟨classMap_E κ i, classMap_F κ i, classMap_H κ i⟩

/-- The class map of a component sends the elements `K_i` of its nodes to the elements `K_i` of
`UhComp.ofSeries k C t`, formed with the parameter of the component, and those of the other nodes to
`1`. -/
theorem classMap_K_eq (κ : C.Component) (i : I) [Decidable (C.component i = κ)] :
    classMap k C t κ (UhB.K k C (t κ) i : UhB k C (t κ)) =
      if C.component i = κ then (K k C t i : ofSeries k C t) else 1 :=
  classMap_K κ i

/-- The images of the class maps of two different components commute. -/
theorem commute_classMap_of_ne {κ κ' : C.Component} (h : κ ≠ κ') (x : UhB k C (t κ))
    (y : UhB k C (t κ')) : Commute (classMap k C t κ x) (classMap k C t κ' y) :=
  commute_classMap h x y

/-- The class maps are compatible with the coproducts:
`Δ (ι_κ x) = (ι_κ ⊗̂ ι_κ) (Δ_κ x)`. -/
theorem comul_classMap_eq [DecidableEq I] (κ : C.Component) (x : UhB k C (t κ)) :
    comul k C t (classMap k C t κ x) =
      Hadic.completedTensorMap k (classMap k C t κ) (classMap k C t κ)
        (UhB.comul k C (t κ) x) :=
  comul_classMap k C t κ x

end ClassMap

section Notion

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I)
  (B : {B : I → I → k // (∀ i j, B i j = B j i) ∧ (∀ i j, 2 * B i j = B i i * C.cartan i j) ∧
    ∀ i, IsUnit (B i i)})

/-- **The product over the components, in any order.**  For every list of all the components of
the Dynkin diagram without repetitions, the universal R-matrix of `UhComp k C B` along a
reduced word `w` of the longest element is the product along the list of the images, under the
completed tensor squares of the class maps, of the R-matrices `D Θ⁻¹` of Habiro and Lê along
`w`, each at the constant of the form on its component. -/
theorem rMatrixOp_eq_list_prod_classMap (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w) (l : List C.Component) (hl : l.Nodup) (hall : ∀ κ, κ ∈ l) :
    rMatrixOp k C B hC w hw =
      (l.map fun κ => Hadic.completedTensorMap k (classMap k C (C.formConstant k B) κ)
          (classMap k C (C.formConstant k B) κ)
        (UhB.rMatrixOp k C (C.formConstant k B κ) hC w)).prod :=
  rMatrixOp_eq_list_prod k C (C.formConstant k B) hC w l hl hall

/-- **One constant: the R-matrix of Habiro and Lê.**  For an invariant form with the same
constant `s` on all the components, `B i i = 4 s d_i` for all nodes, the algebra `UhComp` is
the algebra `UhB` at the constant series `s`, and the universal R-matrix is the element
`D Θ⁻¹ = UhB.rMatrixOp` of Habiro and Lê at `s`, whatever the number of components, in the
presentation of the family of the constants of the form, which is the constant family `s`; their
own form is `B i j = d_i a_ij`, with `s = 1/2`. -/
theorem rMatrixOp_const_scale (s : k)
    (B : {B : I → I → k // (∀ i j, B i j = B j i) ∧ (∀ i j, 2 * B i j = B i i * C.cartan i j) ∧
      ∀ i, IsUnit (B i i)})
    (hs : ∀ i, PowerSeries.C s = PowerSeries.C (B.1 i i * algebraMap ℚ k (1 / (4 * C.d i))))
    (hC : C.IsFiniteType) {w : List I} (hw : C.IsLongestWord w) :
    C.formConstant k B = (fun _ => PowerSeries.C s) ∧
      HEq (rMatrixOp k C B hC w hw) (UhB.rMatrixOp k C (PowerSeries.C s) hC w) := by
  have e : C.formConstant k B = fun _ => PowerSeries.C s :=
    C.family_eq_of_form k _ _ B (fun _ => rfl) hs
  refine ⟨e, ?_⟩
  show HEq (rMatrixOp.ofSeries k C (C.formConstant k B) hC w) _
  rw [e]
  exact heq_of_eq (rMatrixOp_const k C _ hC w)

/-- **The inner product of Habiro and Lê.**  For every unit `s` of `k` there is an invariant
form with the constant `s` on all the components, the form `B i j = 2 s d_i a_ij`, and its
universal R-matrix is the element `UhB.rMatrixOp` of Habiro and Lê at the constant series `s`.
For `s = 1/2` the form is `d_i a_ij`, their inner product. -/
theorem exists_form_rMatrixOp_const_scale (s : kˣ) (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w) :
    ∃ B : {B : I → I → k // (∀ i j, B i j = B j i) ∧ (∀ i j, 2 * B i j = B i i * C.cartan i j) ∧
      ∀ i, IsUnit (B i i)},
      (∀ i j, B.1 i j = 2 * (s : k) * C.d i * C.cartan i j) ∧
        C.formConstant k B = (fun _ => PowerSeries.C (s : k)) ∧
        HEq (rMatrixOp k C B hC w hw) (UhB.rMatrixOp k C (PowerSeries.C (s : k)) hC w) :=
  ⟨C.formOfScale k fun _ => s, C.formOfScale_const_apply k s,
    rMatrixOp_const_scale k C (s : k) _ (C.C_eq_C_formOfScale k fun _ => s) hC hw⟩

/-- **A connected Dynkin diagram.**  When there is one component `κ` only, the case of a simple
Lie algebra, the universal R-matrix of `UhComp k C B` is the image of the R-matrix
`D Θ⁻¹` of Habiro and Lê at the constant of the form on `κ`. -/
theorem rMatrixOp_of_subsingleton [Subsingleton C.Component] (hC : C.IsFiniteType)
    {w : List I} (hw : C.IsLongestWord w) (κ : C.Component) :
    rMatrixOp k C B hC w hw =
      Hadic.completedTensorMap k (classMap k C (C.formConstant k B) κ) (classMap k C
          (C.formConstant k B) κ)
        (UhB.rMatrixOp k C (C.formConstant k B κ) hC w) :=
  (rMatrixOp_eq_list_prod k C (C.formConstant k B) hC w [κ] (List.nodup_singleton κ)
    fun κ' => List.mem_singleton.2 (Subsingleton.elim κ' κ)).trans
      ((congrArg List.prod (List.map_singleton ..)).trans (List.prod_singleton ..))

/-- The universal R-matrix is invertible. -/
theorem isUnit_rMatrixOp_of_isLongestWord (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w) : IsUnit (rMatrixOp k C B hC w hw) :=
  isUnit_rMatrixOp k C (C.formConstant k B) hC w

/-- **The classical limit.**  The universal R-matrix is `1` modulo `h`: it is `1 + h • Y` for
an element `Y` of the completed tensor square. -/
theorem exists_rMatrixOp_eq_one_add_smul (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w) :
    ∃ Y : Hadic.completedTensor k (UhComp k C B) (UhComp k C B),
      rMatrixOp k C B hC w hw = 1 + (X : k⟦X⟧) • Y := by
  unfold rMatrixOp rMatrixOp.ofSeries
  exact Hadic.exists_noncommProd_eq_one_add_X_smul k _ _ _ fun κ _ =>
    exists_completedTensorMap_classMap_rMatrixOp_eq k C (C.formConstant k B) κ hC w

/-- **No node.**  For the Cartan datum on the empty index set, where the empty word is the
reduced word of the longest element and there is no component, the universal R-matrix is
`1`. -/
theorem rMatrixOp_of_isEmpty [IsEmpty I] (hC : C.IsFiniteType) :
    rMatrixOp k C B hC [] C.isLongestWord_nil_of_isEmpty = 1 := by
  have : IsEmpty C.Component := ⟨fun κ => Quot.inductionOn κ isEmptyElim⟩
  unfold rMatrixOp rMatrixOp.ofSeries
  exact (Finset.noncommProd_eq_pow_card _ _ _ 1 fun κ _ => isEmptyElim κ).trans (one_pow _)

/-- **The reduced word of the longest element does not matter.**  The universal R-matrix is
the same along any two reduced words of the longest element of the Weyl group, over every
coefficient ring: as Habiro and Lê recall, `Θ` does not depend on the longest reduced
sequence. -/
theorem rMatrixOp_eq_of_isLongestWord (hC : C.IsFiniteType) {w w' : List I}
    (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    rMatrixOp k C B hC w hw = rMatrixOp k C B hC w' hw' := by
  have key : ∀ s : k⟦X⟧, (∃ c : k, IsUnit c ∧ s = PowerSeries.C c) →
      UhB.rMatrixOp k C s hC w = UhB.rMatrixOp k C s hC w' := by
    rintro _ ⟨c, hc, rfl⟩
    exact UhB.rMatrixOp_C_eq_of_isLongestWord k C hC hc hw hw'
  unfold rMatrixOp rMatrixOp.ofSeries
  exact Finset.noncommProd_congr rfl (fun κ _ => congrArg _
    (key (C.formConstant k B κ) (C.exists_isUnit_eq_C_of_form k (C.formConstant k B) B
        (fun _ => rfl) κ))) _

end Notion

section Formula

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : C.Component → k⟦X⟧)

/-- The images in the completed tensor square of the R-matrices `D Θ⁻¹` of the algebras of two
different components commute, so that their product does not depend on an order of the
components. -/
theorem commute_completedTensorMap_classMap_rMatrixOp (hC : C.IsFiniteType) (w w' : List I)
    {κ κ' : C.Component} (h : κ ≠ κ') :
    Commute
      (Hadic.completedTensorMap k (classMap k C t κ) (classMap k C t κ)
        (UhB.rMatrixOp k C (t κ) hC w))
      (Hadic.completedTensorMap k (classMap k C t κ') (classMap k C t κ')
        (UhB.rMatrixOp k C (t κ') hC w')) :=
  Hadic.commute_completedTensorMap k _ _ _ _ (commute_classMap h) (commute_classMap h) _ _

/-- **The diagonal part, every node at the series of its component.**  Along the empty word the
product `rMatrixOp.ofSeries` is `D = exp (h • ∑_{i,j} t_i d_i c_ij d_j • H_i ⊗̂ H_j)`, where
`(c_ij)` is the inverse of the matrix `(d_i a_ij)`. -/
theorem ofSeries_nil (hC : C.IsFiniteType) :
    rMatrixOp.ofSeries k C t hC [] =
      Hadic.exp k ((X : k⟦X⟧) • ∑ i, ∑ j,
        (t (C.component i) *
            PowerSeries.C (algebraMap ℚ k (C.d i * UhB.rMatrix.invPairing C i j * C.d j))) •
          Hadic.tmul k (H k C t i) (H k C t j)) := by
  rw [rMatrixOp_eq_cartanPart_mul]
  exact (congrArg (cartanPart k C t t * ·)
    ((congrArg _ (map_one _)).trans (map_one _))).trans (mul_one _)

/-- **The diagonal part is symmetric.**  The flip of the two tensor factors fixes the product
along the empty word: `D₂₁ = D`. -/
theorem completedTensorComm_ofSeries_nil (hC : C.IsFiniteType) :
    Hadic.completedTensorComm k (ofSeries k C t) (ofSeries k C t)
        (rMatrixOp.ofSeries k C t hC []) =
      rMatrixOp.ofSeries k C t hC [] :=
  completedTensorComm_rMatrixOp_nil k C t hC

/-- **Formula (70) of Habiro and Lê on the generators.**  The diagonal part `D`, the product
along the empty word, satisfies `D (E_i ⊗̂ 1) = (E_i ⊗̂ K_i) D` and
`D (F_i ⊗̂ 1) = (F_i ⊗̂ K_i⁻¹) D`, where `K_i` is the element of the node `i`, formed at the
series of the component of `i`. -/
theorem ofSeries_nil_mul_tmul_generator (hC : C.IsFiniteType) (i : I) :
    rMatrixOp.ofSeries k C t hC [] * Hadic.tmul k (E k C t i) 1 =
        Hadic.tmul k (E k C t i) (K k C t i : ofSeries k C t) * rMatrixOp.ofSeries k C t hC [] ∧
      rMatrixOp.ofSeries k C t hC [] * Hadic.tmul k (F k C t i) 1 =
        Hadic.tmul k (F k C t i) (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) *
          rMatrixOp.ofSeries k C t hC [] :=
  ⟨rMatrixOp_nil_mul_tmul_E_one k C t hC i, rMatrixOp_nil_mul_tmul_F_one k C t hC i⟩

/-- **The explicit formula `R = D Θ⁻¹`.**  Along a word `w` the product `rMatrixOp.ofSeries` is
the diagonal part `D = exp (h • ∑_{i,j} t_i d_i c_ij d_j • H_i ⊗̂ H_j)` times the product, from
the first position `r` of `w` to the last, of the `q`-exponentials
`exp_{v_r⁻²} ((v_r - v_r⁻¹) • F_r ⊗̂ E_r)`.  Here `v_r = e^{d_i t_i h}` for the letter `i` of `w`
at `r`, and `E_r`, `F_r` are the root vectors of `w` at the generators `E_j`, `F_j`, `K_j`,
`K_j⁻¹`, formed with the series of the component of `i`.  For the universal R-matrix the word
is a reduced word of the longest element and `t_i` is the constant series `B i i / (4 d_i)` of
the form. -/
theorem ofSeries_eq_exp_mul_prod_qExp (hC : C.IsFiniteType) (w : List I) :
    rMatrixOp.ofSeries k C t hC w =
      Hadic.exp k ((X : k⟦X⟧) • ∑ i, ∑ j,
        (t (C.component i) *
            PowerSeries.C (algebraMap ℚ k (C.d i * UhB.rMatrix.invPairing C i j * C.d j))) •
          Hadic.tmul k (H k C t i) (H k C t j)) *
        (List.ofFn fun r : Fin w.length =>
          Hadic.qExp k
            (((UhB.q k (t (C.component (w.get r))) ^ C.d (w.get r)) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
            ((((UhB.q k (t (C.component (w.get r))) ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
                (((UhB.q k (t (C.component (w.get r))) ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
              Hadic.tmul k
                (rootVectorF (UhB.q k (t (C.component (w.get r)))) C (E k C t) (F k C t)
                  (fun i => (K k C t i : ofSeries k C t))
                  (fun i => (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t)) w r)
                (rootVectorE (UhB.q k (t (C.component (w.get r)))) C (E k C t) (F k C t)
                  (fun i => (K k C t i : ofSeries k C t))
                  (fun i => (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t)) w r))).prod :=
  (rMatrixOp_eq_cartanPart_mul k C t hC w).trans
    (congrArg (cartanPart k C t t * ·) (completedTensorComm_map_rootPart k C t w))

/-- **One letter.**  Along the word `[i]` the product `rMatrixOp.ofSeries` is its diagonal
part, the product along the empty word, times `exp_{v_i⁻²} ((v_i - v_i⁻¹) • F_i ⊗̂ E_i)` with
`v_i = e^{d_i t_i h}`: the lowering operator stands in the first tensor factor.  In rank one
this is the universal R-matrix. -/
theorem ofSeries_singleton (hC : C.IsFiniteType) (i : I) :
    rMatrixOp.ofSeries k C t hC [i] =
      rMatrixOp.ofSeries k C t hC [] *
        Hadic.qExp k
          (((UhB.q k (t (C.component i)) ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
          ((((UhB.q k (t (C.component i)) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) -
              (((UhB.q k (t (C.component i)) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            Hadic.tmul k (F k C t i) (E k C t i)) := by
  have hE : rootVectorE (UhB.q k (t (C.component i))) C (E k C t) (F k C t)
      (fun i => (K k C t i : ofSeries k C t))
      (fun i => (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t)) [i]
      (0 : Fin (([] : List I).length + 1)) = E k C t i :=
    rootVectorE_cons_zero _ _ _ _ _ _ i []
  have hF : rootVectorF (UhB.q k (t (C.component i))) C (E k C t) (F k C t)
      (fun i => (K k C t i : ofSeries k C t))
      (fun i => (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t)) [i]
      (0 : Fin (([] : List I).length + 1)) = F k C t i :=
    rootVectorF_cons_zero _ _ _ _ _ _ i []
  rw [ofSeries_eq_exp_mul_prod_qExp k C t hC [i], ofSeries_eq_exp_mul_prod_qExp k C t hC [],
    List.ofFn_zero, List.prod_nil, mul_one, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one, List.get_cons_zero, hE, hF]

end Formula

section DrinfeldJimbo

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [Field k] [Algebra ℚ k]
  (C : CartanDatum I)
  (B : {B : I → I → k // (∀ i j, B i j = B j i) ∧ (∀ i j, 2 * B i j = B i i * C.cartan i j) ∧
    ∀ i, IsUnit (B i i)})

/-- **The theorem of Drinfeld and Jimbo for an invariant form.**  For a Cartan datum of finite
type and a reduced word `w` of the longest element of the Weyl group, over a field of
characteristic zero, the element `rMatrixOp k C B hC w hw` is a universal R-matrix for the
coproduct of `UhComp k C B`: it is invertible, `R Δ(x) = Δᵒᵖ(x) R` for all `x`,
`(Δ ⊗̂ id) R = R₁₃ R₂₃` and `(id ⊗̂ Δ) R = R₁₃ R₁₂`. -/
theorem isUniversalRMatrix_rMatrixOp_of_isLongestWord (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w) :
    Hadic.IsUniversalRMatrix k (UhComp.comul k C B) (rMatrixOp k C B hC w hw) :=
  isUniversalRMatrix_rMatrixOp k C (C.formConstant k B) hC w fun κ =>
    UhB.isUniversalRMatrix_rMatrixOp k C (C.formConstant k B κ) hC
      (by
        obtain ⟨c, hc, h⟩ := C.exists_isUnit_eq_C_of_form k (C.formConstant k B) B (fun _ => rfl) κ
        rw [h, constantCoeff_C]
        exact hc.ne_zero) hw

/-- The universal R-matrix intertwines the coproduct of `UhComp k C B` with its opposite:
`R Δ(x) = Δᵒᵖ(x) R` for every `x`. -/
theorem rMatrixOp_mul_comul (hC : C.IsFiniteType) {w : List I} (hw : C.IsLongestWord w)
    (x : UhComp k C B) :
    rMatrixOp k C B hC w hw * UhComp.comul k C B x =
      Hadic.completedTensorComm k (UhComp k C B) (UhComp k C B) (UhComp.comul k C B x) *
        rMatrixOp k C B hC w hw :=
  (isUniversalRMatrix_rMatrixOp_of_isLongestWord k C B hC hw).mul_comul x

end DrinfeldJimbo

section RankOne

/-- **Rank one: one word.**  For a Cartan datum of rank one the one-letter word is the only
reduced word of the longest element, so there the universal R-matrix does not depend on the
word over any coefficient ring. -/
theorem rMatrixOp_eq_of_unit (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum Unit)
    (B : {B : Unit → Unit → k // (∀ i j, B i j = B j i) ∧
      (∀ i j, 2 * B i j = B i i * C.cartan i j) ∧ ∀ i, IsUnit (B i i)})
    (hC : C.IsFiniteType) {w : List Unit} (hw : C.IsLongestWord w) :
    rMatrixOp k C B hC w hw =
      rMatrixOp k C B hC [()] (C.isLongestWord_singleton ()) := by
  obtain rfl := hw.eq_singleton ()
  rfl

/-- **The form with `(α, α) = 4 d` in rank one.**  The tests of this section take the
universal R-matrix of a Cartan datum of rank one over `ℚ` for the invariant form
`CartanDatum.formOfScale` with the constant `1`: its value `(α, α)` is `4 d`, its family of
constants is the constant family `1`, in the presentation of which the universal R-matrix is
`rMatrixOp.ofSeries`, the element `D Θ⁻¹ = UhB.rMatrixOp` of Habiro and Lê at the constant
series `1` along the one-letter word. -/
theorem rMatrixOp_formOfScale_one (C : CartanDatum Unit) (hC : C.IsFiniteType) :
    (C.formOfScale ℚ fun _ => 1).1 () () = 4
        * (C.d () : ℚ) ∧
      HEq (rMatrixOp ℚ C (C.formOfScale ℚ fun
          _ => 1) hC [()] (C.isLongestWord_singleton ()))
        (rMatrixOp.ofSeries ℚ C (fun _ => PowerSeries.C ((1 : ℚˣ) : ℚ)) hC [()]) ∧
      rMatrixOp.ofSeries ℚ C (fun _ => PowerSeries.C ((1 : ℚˣ) : ℚ)) hC [()] =
        UhB.rMatrixOp ℚ C (PowerSeries.C ((1 : ℚˣ) : ℚ)) hC [()] := by
  refine ⟨?_, ?_, rMatrixOp_const ℚ C _ hC [()]⟩
  · rw [C.formOfScale_const_apply ℚ 1 () (), C.cartan_diag, Units.val_one]
    push_cast
    ring
  · show HEq (rMatrixOp.ofSeries ℚ C (C.formConstant ℚ (C.formOfScale ℚ fun _ => 1)) hC [()]) _
    rw [C.family_eq_of_form ℚ (C.formConstant ℚ (C.formOfScale ℚ fun _ => 1))
      (fun _ => PowerSeries.C ((1 : ℚˣ) : ℚ)) _ (fun _ => rfl)
      (C.C_eq_C_formOfScale ℚ fun _ => 1)]

/-- **The R-matrix is not symmetric.**  In rank one, over `ℚ` for the form with the constant
`1`, the universal R-matrix differs from its flip `R₂₁`: in the vector representation the
entry at `F ⊗ E` is `2 d h + ⋯` and the entry at `E ⊗ F` is `0`. -/
theorem completedTensorComm_rMatrixOp_ne (C : CartanDatum Unit) (hC : C.IsFiniteType) :
    Hadic.completedTensorComm ℚ _ _
        (rMatrixOp.ofSeries ℚ C (fun _ => PowerSeries.C ((1 : ℚˣ) : ℚ)) hC [()]) ≠
      rMatrixOp.ofSeries ℚ C (fun _ => PowerSeries.C ((1 : ℚˣ) : ℚ)) hC [()] := by
  have key : ∀ t : ℚ⟦X⟧, t = 1 →
      Hadic.completedTensorComm ℚ (UhB ℚ C t) (UhB ℚ C t) (UhB.rMatrixOp ℚ C t hC [()]) ≠
        UhB.rMatrixOp ℚ C t hC [()] := by
    rintro t rfl
    exact UhB.completedTensorComm_rMatrixOp_ne C hC
  intro h
  refine key (PowerSeries.C ((1 : ℚˣ) : ℚ)) (by rw [Units.val_one, map_one]) ?_
  rw [← (rMatrixOp_formOfScale_one C hC).2.2]
  exact h

/-- **The other normalisation is another element.**  In rank one, over `ℚ` for the form with
the constant `1`, the product `R̃ R̊ = UhB.rMatrix` of Lyubashenko's normalisation along the
one-letter word is not the universal R-matrix `D Θ⁻¹`. -/
theorem rMatrix_singleton_ne_rMatrixOp (C : CartanDatum Unit) (hC : C.IsFiniteType) :
    UhB.rMatrix ℚ C (PowerSeries.C ((1 : ℚˣ) : ℚ)) hC [()] ≠
      rMatrixOp.ofSeries ℚ C (fun _ => PowerSeries.C ((1 : ℚˣ) : ℚ)) hC [()] := by
  have key : ∀ t : ℚ⟦X⟧, t = 1 → UhB.rMatrix ℚ C t hC [()] ≠ UhB.rMatrixOp ℚ C t hC [()] := by
    rintro t rfl
    exact UhB.rMatrix_singleton_ne_rMatrixOp_singleton C hC
  rw [(rMatrixOp_formOfScale_one C hC).2.2]
  exact key _ (by rw [Units.val_one, map_one])

/-- **Not the diagonal part alone.**  In rank one, over `ℚ` for the form with the constant
`1`, the diagonal part `D` is not the universal R-matrix `D Θ⁻¹`: the factor `Θ⁻¹` is not
`1`. -/
theorem diagonalPart_ne_rMatrixOp (C : CartanDatum Unit) (hC : C.IsFiniteType) :
    ((UhB.diagonalPart ℚ C (PowerSeries.C ((1 : ℚˣ) : ℚ)) hC :
        (Hadic.completedTensor ℚ (UhB ℚ C (PowerSeries.C ((1 : ℚˣ) : ℚ)))
          (UhB ℚ C (PowerSeries.C ((1 : ℚˣ) : ℚ))))ˣ) :
        Hadic.completedTensor ℚ (UhB ℚ C (PowerSeries.C ((1 : ℚˣ) : ℚ)))
          (UhB ℚ C (PowerSeries.C ((1 : ℚˣ) : ℚ)))) ≠
      rMatrixOp.ofSeries ℚ C (fun _ => PowerSeries.C ((1 : ℚˣ) : ℚ)) hC [()] := by
  have key : ∀ t : ℚ⟦X⟧, t = 1 →
      ((UhB.diagonalPart ℚ C t hC : (Hadic.completedTensor ℚ (UhB ℚ C t) (UhB ℚ C t))ˣ) :
        Hadic.completedTensor ℚ (UhB ℚ C t) (UhB ℚ C t)) ≠ UhB.rMatrixOp ℚ C t hC [()] := by
    rintro t rfl
    exact UhB.diagonalPart_ne_rMatrixOp C hC
  rw [(rMatrixOp_formOfScale_one C hC).2.2]
  exact key _ (by rw [Units.val_one, map_one])

/-- **Not the factor `Θ⁻¹` alone.**  In rank one, over `ℚ` for the form with the constant `1`,
the inverse of the quasi-R-matrix `Θ` is not the universal R-matrix `D Θ⁻¹`: the diagonal part
`D` is not `1`. -/
theorem inverse_quasiRMatrixOp_ne_rMatrixOp (C : CartanDatum Unit) (hC : C.IsFiniteType) :
    Ring.inverse (UhB.quasiRMatrixOp ℚ C (PowerSeries.C ((1 : ℚˣ) : ℚ)) [()]) ≠
      rMatrixOp.ofSeries ℚ C (fun _ => PowerSeries.C ((1 : ℚˣ) : ℚ)) hC [()] := by
  have key : ∀ t : ℚ⟦X⟧, t = 1 →
      Ring.inverse (UhB.quasiRMatrixOp ℚ C t [()]) ≠ UhB.rMatrixOp ℚ C t hC [()] := by
    rintro t rfl
    exact UhB.inverse_quasiRMatrixOp_singleton_ne_rMatrixOp_singleton C hC
  rw [(rMatrixOp_formOfScale_one C hC).2.2]
  exact key _ (by rw [Units.val_one, map_one])

/-- **A value in the vector representation.**  In rank one, over `ℚ` for the form with the
constant `1`, the entry of the universal R-matrix at `(e₀ ⊗ e₀, e₀ ⊗ e₀)` in the tensor square
of the vector representation is `e^{d h / 2}`, the value of `D = exp ((d h / 2) • H ⊗ H)` on
the highest weight vector: its linear coefficient in `h` is `d / 2`. -/
theorem coeff_one_tensorRep_rankOneRep_rMatrixOp (C : CartanDatum Unit) (hC : C.IsFiniteType) :
    coeff 1 (Hadic.tensorRep ℚ (UhB.rankOneRep ℚ C (PowerSeries.C ((1 : ℚˣ) : ℚ)))
      (UhB.rankOneRep ℚ C (PowerSeries.C ((1 : ℚˣ) : ℚ)))
      (rMatrixOp.ofSeries ℚ C (fun _ => PowerSeries.C ((1 : ℚˣ) : ℚ)) hC [()]) (0, 0) (0, 0)) =
      (C.d () : ℚ) / 2 := by
  have key : ∀ t : ℚ⟦X⟧, t = 1 →
      coeff 1 (Hadic.tensorRep ℚ (UhB.rankOneRep ℚ C t) (UhB.rankOneRep ℚ C t)
        (UhB.rMatrixOp ℚ C t hC [()]) (0, 0) (0, 0)) = (C.d () : ℚ) / 2 := by
    rintro t rfl
    exact UhB.coeff_one_tensorRep_rankOneRep_rMatrixOp_singleton C hC
  rw [(rMatrixOp_formOfScale_one C hC).2.2]
  exact key _ (by rw [Units.val_one, map_one])

/-- **The order of the two tensor factors in rank one.**  In rank one, over `ℚ` for the form
with the constant `1`, the universal R-matrix `D Θ⁻¹` has its off-diagonal part along `F ⊗ E`
only: in the tensor square of the vector representation its entry from `e₁ ⊗ e₀` to `e₀ ⊗ e₁`
is `0`, and its entry from `e₀ ⊗ e₁` to `e₁ ⊗ e₀` has the linear coefficient `2 d`. -/
theorem tensorRep_rankOneRep_rMatrixOp_apply_E_F (C : CartanDatum Unit) (hC : C.IsFiniteType) :
    Hadic.tensorRep ℚ (UhB.rankOneRep ℚ C (PowerSeries.C ((1 : ℚˣ) : ℚ)))
        (UhB.rankOneRep ℚ C (PowerSeries.C ((1 : ℚˣ) : ℚ)))
        (rMatrixOp.ofSeries ℚ C (fun _ => PowerSeries.C ((1 : ℚˣ) : ℚ)) hC [()])
        (0, 1) (1, 0) = 0 ∧
      coeff 1 (Hadic.tensorRep ℚ (UhB.rankOneRep ℚ C (PowerSeries.C ((1 : ℚˣ) : ℚ)))
        (UhB.rankOneRep ℚ C (PowerSeries.C ((1 : ℚˣ) : ℚ)))
        (rMatrixOp.ofSeries ℚ C (fun _ => PowerSeries.C ((1 : ℚˣ) : ℚ)) hC [()])
        (1, 0) (0, 1)) = 2 * (C.d () : ℚ) := by
  have key : ∀ t : ℚ⟦X⟧, t = 1 →
      Hadic.tensorRep ℚ (UhB.rankOneRep ℚ C t) (UhB.rankOneRep ℚ C t)
          (UhB.rMatrixOp ℚ C t hC [()]) (0, 1) (1, 0) = 0 ∧
        coeff 1 (Hadic.tensorRep ℚ (UhB.rankOneRep ℚ C t) (UhB.rankOneRep ℚ C t)
          (UhB.rMatrixOp ℚ C t hC [()]) (1, 0) (0, 1)) = 2 * (C.d () : ℚ) := by
    rintro t rfl
    exact ⟨UhB.tensorRep_rankOneRep_rMatrixOp_singleton_apply_E_F C hC,
      UhB.coeff_one_tensorRep_rankOneRep_rMatrixOp_singleton_apply_F_E C hC⟩
  rw [(rMatrixOp_formOfScale_one C hC).2.2]
  exact key _ (by rw [Units.val_one, map_one])

end RankOne

section TypeA1A1

open CartanDatum Kronecker

variable (k : Type*) [CommRing k] [Algebra ℚ k] (t : typeA1A1.Component → k⟦X⟧)

/-- The Cartan datum of type `A₁ × A₁`, two vertices and no edge, is of finite type, and
`[0, 1]` is a reduced word of the longest element of its Weyl group: the tests of this section
are not empty. -/
theorem isFiniteType_typeA1A1 : typeA1A1.IsFiniteType ∧ typeA1A1.IsLongestWord [0, 1] :=
  ⟨typeA1A1_isFiniteType, isLongestWord_typeA1A1⟩

/-- The representation `pairRep k t` of `UhComp.ofSeries k typeA1A1 t` on `k⟦X⟧² ⊗ k⟦X⟧²`, in
which the tests of this section evaluate the universal R-matrix, for every pair of series: `E_0`
and `E_1` act by the matrix `!![0, 1; 0, 0]` on the first factor and on the second. -/
theorem pairRep_E_eq :
    pairRep k t (E k typeA1A1 t 0) = !![0, 1; 0, 0] ⊗ₖ 1 ∧
      pairRep k t (E k typeA1A1 t 1) = 1 ⊗ₖ !![0, 1; 0, 0] :=
  ⟨pairRep_E k t 0, pairRep_E k t 1⟩

/-- In the representation `pairRep k t`, `F_0` and `F_1` act by the matrix `!![0, 0; 1, 0]` on
the first factor and on the second. -/
theorem pairRep_F_eq :
    pairRep k t (F k typeA1A1 t 0) = !![0, 0; 1, 0] ⊗ₖ 1 ∧
      pairRep k t (F k typeA1A1 t 1) = 1 ⊗ₖ !![0, 0; 1, 0] :=
  ⟨pairRep_F k t 0, pairRep_F k t 1⟩

/-- In the representation `pairRep k t`, `H_0` and `H_1` act by the matrix `!![1, 0; 0, -1]` on
the first factor and on the second. -/
theorem pairRep_H_eq :
    pairRep k t (H k typeA1A1 t 0) = !![1, 0; 0, -1] ⊗ₖ 1 ∧
      pairRep k t (H k typeA1A1 t 1) = 1 ⊗ₖ !![1, 0; 0, -1] :=
  ⟨pairRep_H k t 0, pairRep_H k t 1⟩

/-- **Type `A₁ × A₁` with two series.**  In the tensor square of the representation
`ρ = pairRep k t` the product `rMatrixOp.ofSeries` along the word `[0, 1]` is the product over
the two vertices `i` of
`exp ((h t_i / 2) • ρ(H_i) ⊗ ρ(H_i)) (1 + (v_i - v_i⁻¹) • ρ(F_i) ⊗ ρ(E_i))`, `v_i = e^{t_i h}`:
each vertex comes with the series `t_i` of its own component. -/
theorem tensorRep_pairRep_ofSeries (hC : typeA1A1.IsFiniteType) :
    Hadic.tensorRep k (pairRep k t) (pairRep k t) (rMatrixOp.ofSeries k typeA1A1 t hC [0, 1]) =
      ([0, 1].map fun i : Fin 2 =>
        Hadic.exp k ((X * t (typeA1A1.component i) * PowerSeries.C (algebraMap ℚ k (1 / 2))) •
            (pairRep k t (H k typeA1A1 t i) ⊗ₖ pairRep k t (H k typeA1A1 t i))) *
          (1 + (((UhB.q k (t (typeA1A1.component i)) : k⟦X⟧ˣ) : k⟦X⟧) -
              (((UhB.q k (t (typeA1A1.component i)))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            (pairRep k t (F k typeA1A1 t i) ⊗ₖ pairRep k t (E k typeA1A1 t i)))).prod := by
  rw [map_rMatrixOp_typeA1A1 (pairRep k t) _ hC (Hadic.tensorRep_tmul k _ _) (pairRep_E k t)
    (pairRep_F k t) (pairRep_H k t), List.map_cons, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_cons, List.prod_nil, mul_one, pairRep_H, pairRep_H, pairRep_F, pairRep_F,
    pairRep_E, pairRep_E, mul_smul (X * t (typeA1A1.component 0)),
    mul_smul (X * t (typeA1A1.component 1)), exp_smul_kronecker_pairH_zero,
    exp_smul_kronecker_pairH_one]

/-- **The entry of `F_0 ⊗ E_0`.**  The entry of the image of the product along `[0, 1]` from
`(e₀ ⊗ e₀) ⊗ (e₁ ⊗ e₀)` to `(e₁ ⊗ e₀) ⊗ (e₀ ⊗ e₀)` is
`e^{-t₀ h / 2} (v₀ - v₀⁻¹) e^{t₁ h / 2}`, `v₀ = e^{t₀ h}`. -/
theorem tensorRep_pairRep_ofSeries_apply_F_E (hC : typeA1A1.IsFiniteType) :
    Hadic.tensorRep k (pairRep k t) (pairRep k t) (rMatrixOp.ofSeries k typeA1A1 t hC [0, 1])
        ((1, 0), (0, 0)) ((0, 0), (1, 0)) =
      ((UhB.q k (-(t (typeA1A1.component 0) * PowerSeries.C (algebraMap ℚ k (1 / 2)))) :
          k⟦X⟧ˣ) : k⟦X⟧) *
        (((UhB.q k (t (typeA1A1.component 0)) : k⟦X⟧ˣ) : k⟦X⟧) -
          (((UhB.q k (t (typeA1A1.component 0)))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) *
        ((UhB.q k (t (typeA1A1.component 1) * PowerSeries.C (algebraMap ℚ k (1 / 2))) :
          k⟦X⟧ˣ) : k⟦X⟧) :=
  map_rMatrixOp_typeA1A1_apply_zero (pairRep k t) _ hC (Hadic.tensorRep_tmul k _ _)
    (pairRep_E k t) (pairRep_F k t) (pairRep_H k t)

/-- **A diagonal entry.**  The entry of the image of the product along `[0, 1]` at
`(e₀ ⊗ e₀) ⊗ (e₀ ⊗ e₀)` is `e^{t₀ h / 2} e^{t₁ h / 2}`. -/
theorem tensorRep_pairRep_ofSeries_apply_diag (hC : typeA1A1.IsFiniteType) :
    Hadic.tensorRep k (pairRep k t) (pairRep k t) (rMatrixOp.ofSeries k typeA1A1 t hC [0, 1])
        ((0, 0), (0, 0)) ((0, 0), (0, 0)) =
      ((UhB.q k (t (typeA1A1.component 0) * PowerSeries.C (algebraMap ℚ k (1 / 2))) :
          k⟦X⟧ˣ) : k⟦X⟧) *
        ((UhB.q k (t (typeA1A1.component 1) * PowerSeries.C (algebraMap ℚ k (1 / 2))) :
          k⟦X⟧ˣ) : k⟦X⟧) :=
  map_rMatrixOp_typeA1A1_apply_diag (pairRep k t) _ hC (Hadic.tensorRep_tmul k _ _)
    (pairRep_E k t) (pairRep_F k t) (pairRep_H k t)

section Form

variable (B : {B : Fin 2 → Fin 2 → k // (∀ i j, B i j = B j i) ∧
    (∀ i j, 2 * B i j = B i i * typeA1A1.cartan i j) ∧ ∀ i, IsUnit (B i i)})

/-- **Each vertex is deformed at the square length of its own root: the vertex `0`.**  In the
tensor square of the representation `ρ = pairRep k t` of `UhComp k typeA1A1 B`, the linear
coefficient in `h` of the entry of `F_0 ⊗ E_0` of the image of the universal R-matrix is
`(α_0, α_0) / 2 = B 0 0 / 2`. -/
theorem coeff_one_tensorRep_pairRep_rMatrixOp_zero (hC : typeA1A1.IsFiniteType) :
    coeff 1 (Hadic.tensorRep k (pairRep k (typeA1A1.formConstant k B)) (pairRep k
        (typeA1A1.formConstant k B))
        (rMatrixOp k typeA1A1 B hC [0, 1] isLongestWord_typeA1A1)
        ((1, 0), (0, 0)) ((0, 0), (1, 0))) = B.1 0 0 * algebraMap ℚ k (1 / 2) := by
  refine (coeff_one_map_rMatrixOp_typeA1A1 (pairRep k (typeA1A1.formConstant k B)) _ hC
      (Hadic.tensorRep_tmul k _ _)
    (pairRep_E k (typeA1A1.formConstant k B)) (pairRep_F k (typeA1A1.formConstant k B))
        (pairRep_H k (typeA1A1.formConstant k B))).1.trans ?_
  have h2 : (2 : k) * algebraMap ℚ k (1 / (4 * ((1 : ℕ) : ℚ))) = algebraMap ℚ k (1 / 2) := by
    rw [← map_ofNat (algebraMap ℚ k) 2, ← map_mul]
    norm_num
  rw [show typeA1A1.formConstant k B (typeA1A1.component 0) = PowerSeries.C
    (B.1 0 0 * algebraMap ℚ k (1 /
        (4 * typeA1A1.d 0))) from rfl, constantCoeff_C, typeA1A1_d, mul_left_comm, h2]

/-- **Each vertex is deformed at the square length of its own root: the vertex `1`.**  The
linear coefficient in `h` of the entry of `F_1 ⊗ E_1` of the image of the universal R-matrix
is `(α_1, α_1) / 2 = B 1 1 / 2`. -/
theorem coeff_one_tensorRep_pairRep_rMatrixOp_one (hC : typeA1A1.IsFiniteType) :
    coeff 1 (Hadic.tensorRep k (pairRep k (typeA1A1.formConstant k B)) (pairRep k
        (typeA1A1.formConstant k B))
        (rMatrixOp k typeA1A1 B hC [0, 1] isLongestWord_typeA1A1)
        ((0, 1), (0, 0)) ((0, 0), (0, 1))) = B.1 1 1 * algebraMap ℚ k (1 / 2) := by
  refine (coeff_one_map_rMatrixOp_typeA1A1 (pairRep k (typeA1A1.formConstant k B)) _ hC
      (Hadic.tensorRep_tmul k _ _)
    (pairRep_E k (typeA1A1.formConstant k B)) (pairRep_F k (typeA1A1.formConstant k B))
        (pairRep_H k (typeA1A1.formConstant k B))).2.1.trans ?_
  have h2 : (2 : k) * algebraMap ℚ k (1 / (4 * ((1 : ℕ) : ℚ))) = algebraMap ℚ k (1 / 2) := by
    rw [← map_ofNat (algebraMap ℚ k) 2, ← map_mul]
    norm_num
  rw [show typeA1A1.formConstant k B (typeA1A1.component 1) = PowerSeries.C
    (B.1 1 1 * algebraMap ℚ k (1 /
        (4 * typeA1A1.d 1))) from rfl, constantCoeff_C, typeA1A1_d, mul_left_comm, h2]

/-- **The order of the two tensor factors.**  The entry of `E_0 ⊗ F_0` of the image of the
universal R-matrix, from `(e₁ ⊗ e₀) ⊗ (e₀ ⊗ e₀)` to `(e₀ ⊗ e₀) ⊗ (e₁ ⊗ e₀)`, vanishes: the
lowering operators stand in the first tensor factor, the raising operators in the second. -/
theorem tensorRep_pairRep_rMatrixOp_apply_E_F (hC : typeA1A1.IsFiniteType) :
    Hadic.tensorRep k (pairRep k (typeA1A1.formConstant k B)) (pairRep k
        (typeA1A1.formConstant k B))
        (rMatrixOp k typeA1A1 B hC [0, 1] isLongestWord_typeA1A1)
        ((0, 0), (1, 0)) ((1, 0), (0, 0)) = 0 :=
  map_rMatrixOp_typeA1A1_apply_flip (pairRep k (typeA1A1.formConstant k B)) _ hC
    (Hadic.tensorRep_tmul k _ _) (pairRep_E k (typeA1A1.formConstant k B)) (pairRep_F k
        (typeA1A1.formConstant k B)) (pairRep_H k (typeA1A1.formConstant k B))

end Form

/-- **The two square lengths are independent.**  For all units `a`, `b` of `k` there is an
invariant form on type `A₁ × A₁` with `(α_0, α_0) = 4 a` and `(α_1, α_1) = 4 b`, with the
family of its constants, for which the linear coefficient of the entry of `F_0 ⊗ E_0` of the
image of the universal R-matrix is `2 a`: the universal R-matrix of `UhComp` is not that of an
algebra with one parameter. -/
theorem exists_coeff_one_tensorRep_pairRep_rMatrixOp (hC : typeA1A1.IsFiniteType) (a b : kˣ) :
    ∃ B : {B : Fin 2 → Fin 2 → k // (∀ i j, B i j = B j i) ∧
      (∀ i j, 2 * B i j = B i i * typeA1A1.cartan i j) ∧ ∀ i, IsUnit (B i i)},
      B.1 0 0 = 4 * (a : k) ∧ B.1 1 1 = 4 * (b : k) ∧
        coeff 1 (Hadic.tensorRep k (pairRep k (typeA1A1.formConstant k B))
          (pairRep k (typeA1A1.formConstant k B))
          (rMatrixOp k typeA1A1 B hC [0, 1] isLongestWord_typeA1A1)
          ((1, 0), (0, 0)) ((0, 0), (1, 0))) = 2 * (a : k) := by
  obtain ⟨c, h0, h1⟩ := typeA1A1_exists_family a b
  have hB : ∀ i, (typeA1A1.formOfScale k c).1 i i = 4 * (c (typeA1A1.component i) : k) :=
    fun i => by
      rw [formOfScale_apply, typeA1A1_cartan_self, typeA1A1_d,
        show 2 * ((1 : ℕ) : ℚ) * ((2 : ℤ) : ℚ) = 4 by norm_num, map_ofNat, mul_comm]
  refine ⟨typeA1A1.formOfScale k c, by rw [hB, h0], by rw [hB, h1], ?_⟩
  rw [coeff_one_tensorRep_pairRep_rMatrixOp_zero k (typeA1A1.formOfScale k c) hC, hB, h0,
    mul_right_comm, ← map_ofNat (algebraMap ℚ k) 4, ← map_mul,
    show (4 : ℚ) * (1 / 2) = 2 by norm_num, map_ofNat]

end TypeA1A1

section FiniteTypeExamples

open CartanDatum Kronecker

variable (k : Type*) [CommRing k] [Algebra ℚ k]

/-- The unit `1/2` of a commutative `ℚ`-algebra, the constant of the inner product of Habiro
and Lê. -/
noncomputable def half : kˣ :=
  Units.map (algebraMap ℚ k).toMonoidHom (Units.mk0 (1 / 2 : ℚ) (by norm_num))

/-- The constant series of the unit `1/2` is the parameter at which `q = e^{h/2}`. -/
theorem C_half : PowerSeries.C (half k : k) = UhB.halfParameter k :=
  rfl

/-- The inner product of Habiro and Lê on the simple roots, `d_i a_ij`: the form with the
constant `1/2` on every component. -/
noncomputable def halfForm {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (_hC : C.IsFiniteType) :
    {B : I → I → k // (∀ i j, B i j = B j i) ∧ (∀ i j, 2 * B i j = B i i * C.cartan i j) ∧
      ∀ i, IsUnit (B i i)} :=
  C.formOfScale k fun _ => half k

/-- The family of the constants of the inner product of Habiro and Lê is the constant family
`1/2`. -/
theorem formConstant_halfForm {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (hC : C.IsFiniteType) :
    C.formConstant k (halfForm k C hC) = fun _ => PowerSeries.C (half k : k) :=
  C.family_eq_of_form k _ _ (halfForm k C hC) (fun _ => rfl)
    (C.C_eq_C_formOfScale k fun _ => half k)

/-- **`U_h(𝔰𝔩₂)`, finite type proved.**  For type `A₁` and the inner product with `(α, α) = 2`
the universal R-matrix is, in the presentation at the constant `1/2`, the diagonal part `D`
times `exp_{v⁻²} ((v - v⁻¹) • F ⊗̂ E)`, `v = e^{h/2}`, and it is a universal R-matrix. -/
theorem rMatrixOp_typeA_one :
    (halfForm k (typeA 1) (isFiniteType_typeA 1)).1 0 0 = 2 ∧
      HEq (rMatrixOp k (typeA 1) (halfForm k (typeA 1) (isFiniteType_typeA 1))
          typeA1_isFiniteType_and_isIndecomposable.1 [0] isLongestWord_typeA_one)
        (((UhB.diagonalPart k (typeA 1) (PowerSeries.C (half k : k))
            typeA1_isFiniteType_and_isIndecomposable.1 :
          (Hadic.completedTensor k (UhB k (typeA 1) (PowerSeries.C (half k : k)))
            (UhB k (typeA 1) (PowerSeries.C (half k : k))))ˣ) :
          Hadic.completedTensor k (UhB k (typeA 1) (PowerSeries.C (half k : k)))
            (UhB k (typeA 1) (PowerSeries.C (half k : k)))) *
          Hadic.qExp k
            (((UhB.q k (PowerSeries.C (half k : k)) ^ (typeA 1).d 0) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
            ((((UhB.q k (PowerSeries.C (half k : k)) ^ (typeA 1).d 0 : k⟦X⟧ˣ) : k⟦X⟧) -
                (((UhB.q k (PowerSeries.C (half k : k)) ^ (typeA 1).d 0)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
              Hadic.tmul k (UhB.F k (typeA 1) (PowerSeries.C (half k : k)) 0)
                (UhB.E k (typeA 1) (PowerSeries.C (half k : k)) 0))) ∧
      Hadic.IsUniversalRMatrix k (UhComp.comul k (typeA 1) (halfForm k (typeA 1)
          (isFiniteType_typeA 1)))
        (rMatrixOp k (typeA 1) (halfForm k (typeA 1) (isFiniteType_typeA 1))
          typeA1_isFiniteType_and_isIndecomposable.1 [0] isLongestWord_typeA_one) := by
  refine ⟨?_, (rMatrixOp_const_scale k (typeA 1) (half k : k) _
      ((typeA 1).C_eq_C_formOfScale k fun _ => half k) _ isLongestWord_typeA_one).2.trans
    (heq_of_eq ?_),
    isUniversalRMatrix_rMatrixOp_of_isUnit k _ _ _ isLongestWord_typeA_one
      ((typeA 1).exists_isUnit_eq_C_of_form k _ _ fun _ => rfl)⟩
  · rw [halfForm, formOfScale_apply, CartanDatum.cartan_diag,
      show ((half k : kˣ) : k) = algebraMap ℚ k (1 / 2) from rfl, ← map_mul,
      ← map_ofNat (algebraMap ℚ k) 2, show (typeA 1).d 0 = 1 from rfl]
    norm_num
  · rw [UhB.rMatrixOp, UhB.inverse_quasiRMatrixOp_singleton]

/-- **`U_h(𝔰𝔩₃)`, finite type proved.**  For type `A₂` and the inner product `d_i a_ij` of
Habiro and Lê the universal R-matrix is a universal R-matrix and is the same along the two
longest reduced words `[0, 1, 0]` and `[1, 0, 1]`. -/
theorem rMatrixOp_typeA_two :
    Hadic.IsUniversalRMatrix k (UhComp.comul k (typeA 2) (halfForm k (typeA 2) (isFiniteType_typeA
        2)))
        (rMatrixOp k (typeA 2) (halfForm k (typeA 2) (isFiniteType_typeA 2)) (isFiniteType_typeA
            2) [0, 1, 0]
          isLongestWord_typeA_two) ∧
      rMatrixOp k (typeA 2) (halfForm k (typeA 2) (isFiniteType_typeA 2)) (isFiniteType_typeA 2)
          [0, 1, 0]
          isLongestWord_typeA_two =
        rMatrixOp k (typeA 2) (halfForm k (typeA 2) (isFiniteType_typeA 2)) (isFiniteType_typeA 2)
            [1, 0, 1]
          isLongestWord_typeA_two' :=
  ⟨isUniversalRMatrix_rMatrixOp_of_isUnit k _ _ _ isLongestWord_typeA_two
      ((typeA 2).exists_isUnit_eq_C_of_form k _ _ fun _ => rfl),
    rMatrixOp_eq_of_isLongestWord k _ _ _ _ _⟩

/-- **Type `A₁ × A₁`, finite type proved.**  For all units `a`, `b` there is an invariant form
with `(α_0, α_0) = 4 a` and `(α_1, α_1) = 4 b` whose universal R-matrix along `[0, 1]` is a
universal R-matrix with the linear coefficient `2 a` at `F_0 ⊗ E_0`. -/
theorem rMatrixOp_typeA1A1 (a b : kˣ) :
    ∃ B : {B : Fin 2 → Fin 2 → k // (∀ i j, B i j = B j i) ∧
        (∀ i j, 2 * B i j = B i i * typeA1A1.cartan i j) ∧ ∀ i, IsUnit (B i i)},
      B.1 0 0 = 4 * (a : k) ∧ B.1 1 1 = 4 * (b : k) ∧
        Hadic.IsUniversalRMatrix k (UhComp.comul k typeA1A1 B)
          (rMatrixOp k typeA1A1 B typeA1A1_isFiniteType [0, 1] isLongestWord_typeA1A1) ∧
        coeff 1 (Hadic.tensorRep k (pairRep k (typeA1A1.formConstant k B))
          (pairRep k (typeA1A1.formConstant k B))
          (rMatrixOp k typeA1A1 B typeA1A1_isFiniteType [0, 1] isLongestWord_typeA1A1)
          ((1, 0), (0, 0)) ((0, 0), (1, 0))) = 2 * (a : k) := by
  obtain ⟨B, ha, hb, h⟩ :=
    exists_coeff_one_tensorRep_pairRep_rMatrixOp k typeA1A1_isFiniteType a b
  exact ⟨B, ha, hb, isUniversalRMatrix_rMatrixOp_of_isUnit k _ _ _ isLongestWord_typeA1A1
    (typeA1A1.exists_isUnit_eq_C_of_form k _ B fun _ => rfl), h⟩

/-- **`(S ⊗̂ S) R = R`**, the property of a universal R-matrix that Habiro and Lê use, for every
invariant form in every finite type and over every commutative `ℚ`-algebra. -/
theorem completionLinearMap_map_antipode_eq {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I)
    (B : {B : I → I → k // (∀ i j, B i j = B j i) ∧ (∀ i j, 2 * B i j = B i i * C.cartan i j) ∧
      ∀ i, IsUnit (B i i)})
    (hC : C.IsFiniteType) {w : List I} (hw : C.IsLongestWord w) :
    Hadic.completionLinearMap k
        (TensorProduct.map (UhComp.antipode k C B) (UhComp.antipode k C B))
        (rMatrixOp k C B hC w hw) = rMatrixOp k C B hC w hw :=
  completionLinearMap_map_antipode_rMatrixOp k C (C.formConstant k B) hC hw
    (C.exists_isUnit_eq_C_of_form k _ B fun _ => rfl)

/-- **Formula (68) in `U_h(𝔰𝔩₂)`.**  In the presentation at the constant `1/2` there are a bar
involution `ι`, semilinear over `h ↦ -h` and fixing `E`, `F`, `H`, and its completed tensor
square `ι₂`, with `R = D ι₂(Θ)` for the diagonal part `D` and the quasi-R-matrix `Θ`. -/
theorem rMatrixOp_eq_diagonalPart_mul_bar :
    ∃ (ι : UhB k (typeA 1) (PowerSeries.C (half k : k)) →+*
          UhB k (typeA 1) (PowerSeries.C (half k : k)))
      (ι₂ : Hadic.completedTensor k (UhB k (typeA 1) (PowerSeries.C (half k : k)))
            (UhB k (typeA 1) (PowerSeries.C (half k : k))) →+*
          Hadic.completedTensor k (UhB k (typeA 1) (PowerSeries.C (half k : k)))
            (UhB k (typeA 1) (PowerSeries.C (half k : k)))),
      (∀ (r : k⟦X⟧) u, ι (r • u) = evalNegHom r • ι u) ∧
      (∀ i, ι (UhB.E k _ _ i) = UhB.E k _ _ i ∧ ι (UhB.F k _ _ i) = UhB.F k _ _ i ∧
        ι (UhB.H k _ _ i) = UhB.H k _ _ i) ∧
      (∀ (r : k⟦X⟧) z, ι₂ (r • z) = evalNegHom r • ι₂ z) ∧
      (∀ a b, ι₂ (Hadic.tmul k a b) = Hadic.tmul k (ι a) (ι b)) ∧
      HEq (rMatrixOp k (typeA 1) (halfForm k (typeA 1) (isFiniteType_typeA 1))
          typeA1_isFiniteType_and_isIndecomposable.1 [0] isLongestWord_typeA_one)
        (((UhB.diagonalPart k (typeA 1) (PowerSeries.C (half k : k))
            typeA1_isFiniteType_and_isIndecomposable.1 :
          (Hadic.completedTensor k (UhB k (typeA 1) (PowerSeries.C (half k : k)))
            (UhB k (typeA 1) (PowerSeries.C (half k : k))))ˣ) :
          Hadic.completedTensor k (UhB k (typeA 1) (PowerSeries.C (half k : k)))
            (UhB k (typeA 1) (PowerSeries.C (half k : k)))) *
          ι₂ (UhB.quasiRMatrixOp k (typeA 1) (PowerSeries.C (half k : k)) [0])) := by
  have ht : evalNegHom (PowerSeries.C (half k : k)) = PowerSeries.C (half k : k) :=
    UhB.evalNegHom_C _
  obtain ⟨ι, ι₂, hι, hgen, hι₂, hT, hR⟩ :=
    UhB.exists_bar_quasiRMatrixOp_singleton k (typeA 1) ht
  exact ⟨ι, ι₂, hι, hgen, hι₂, hT, (rMatrixOp_const_scale k (typeA 1) (half k : k) _
      ((typeA 1).C_eq_C_formOfScale k fun _ => half k) _ isLongestWord_typeA_one).2.trans
    (heq_of_eq (hR _ 0))⟩

/-- **The mirror identity (76) in `U_h(𝔰𝔩₂)`.**  There are a mirror homomorphism `φ`,
semilinear over `h ↦ -h` with `φ E = -F K`, `φ F = -K⁻¹ E`, `φ H = -H`, and its completed tensor
square `φ₂`, which carries `R`, read in the presentation at the constant `1/2`, to
`(R⁻¹)₂₁`. -/
theorem mirror_rMatrixOp_eq :
    ∃ (φ : UhB k (typeA 1) (PowerSeries.C (half k : k)) →+*
          UhB k (typeA 1) (PowerSeries.C (half k : k)))
      (φ₂ : Hadic.completedTensor k (UhB k (typeA 1) (PowerSeries.C (half k : k)))
            (UhB k (typeA 1) (PowerSeries.C (half k : k))) →+*
          Hadic.completedTensor k (UhB k (typeA 1) (PowerSeries.C (half k : k)))
            (UhB k (typeA 1) (PowerSeries.C (half k : k))))
      (R : Hadic.completedTensor k (UhB k (typeA 1) (PowerSeries.C (half k : k)))
            (UhB k (typeA 1) (PowerSeries.C (half k : k)))),
      (∀ (r : k⟦X⟧) u, φ (r • u) = evalNegHom r • φ u) ∧
      (∀ i, φ (UhB.E k (typeA 1) (PowerSeries.C (half k : k)) i) =
          -(UhB.F k (typeA 1) (PowerSeries.C (half k : k)) i *
            (UhB.K k (typeA 1) (PowerSeries.C (half k : k)) i :
              UhB k (typeA 1) (PowerSeries.C (half k : k)))) ∧
        φ (UhB.H k (typeA 1) (PowerSeries.C (half k : k)) i) =
          -UhB.H k (typeA 1) (PowerSeries.C (half k : k)) i) ∧
      (∀ a b, φ₂ (Hadic.tmul k a b) = Hadic.tmul k (φ a) (φ b)) ∧
      HEq (rMatrixOp k (typeA 1) (halfForm k (typeA 1) (isFiniteType_typeA 1))
          typeA1_isFiniteType_and_isIndecomposable.1 [0] isLongestWord_typeA_one) R ∧
      φ₂ R = Hadic.completedTensorComm k _ _ (Ring.inverse R) := by
  have ht : evalNegHom (PowerSeries.C (half k : k)) = PowerSeries.C (half k : k) :=
    UhB.evalNegHom_C _
  obtain ⟨φ, φ₂, hφ, hE, hF, hH, h₂, hT⟩ := UhB.exists_mirrorHom k (typeA 1) ht
  exact ⟨φ, φ₂, _, hφ, fun i => ⟨hE i, hH i⟩, hT,
    (rMatrixOp_const_scale k (typeA 1) (half k : k) _
      ((typeA 1).C_eq_C_formOfScale k fun _ => half k) _ isLongestWord_typeA_one).2,
    UhB.mirror_rMatrixOp_singleton k _ h₂ ht hE hF hH hT
      typeA1_isFiniteType_and_isIndecomposable.1 0⟩

/-- **The ribbon element of `U_h(𝔰𝔩₂)`.**  Over a field of characteristic zero the sum
`∑ S(R₁) K⁻¹ R₂` of the universal R-matrix `R`, `K⁻¹` being `K_{-2ρ}`, is a ribbon element of
the quasitriangular algebra. -/
theorem isRibbonElement_rMatrixOp (K : Type*) [Field K] [Algebra ℚ K] :
    Hadic.IsRibbonElement K (UhComp.comul K (typeA 1) (halfForm K (typeA 1) (isFiniteType_typeA 1)))
      (counit K (typeA 1) ((typeA 1).formConstant K (halfForm K (typeA 1) (isFiniteType_typeA 1))))
      (UhComp.antipode K (typeA 1) (halfForm K (typeA 1) (isFiniteType_typeA 1)))
      (rMatrixOp K (typeA 1) (halfForm K (typeA 1) (isFiniteType_typeA 1))
        typeA1_isFiniteType_and_isIndecomposable.1 [0] isLongestWord_typeA_one)
      (Hadic.ribbonFormula K (UhComp.antipode K (typeA 1) (halfForm K (typeA 1)
          (isFiniteType_typeA 1)))
        (rMatrixOp K (typeA 1) (halfForm K (typeA 1) (isFiniteType_typeA 1))
          typeA1_isFiniteType_and_isIndecomposable.1 [0] isLongestWord_typeA_one)
        ((genK K (typeA 1) (halfForm K (typeA 1) (isFiniteType_typeA 1)) 0)⁻¹ :
          (UhComp K (typeA 1) (halfForm K (typeA 1) (isFiniteType_typeA 1)))ˣ)) := by
  have key : ∀ t : (typeA 1).Component → K⟦X⟧, t = (fun _ => PowerSeries.C (half K : K)) →
      Hadic.IsRibbonElement K (ofSeries.comul K (typeA 1) t) (counit K (typeA 1) t)
        (ofSeries.antipode K (typeA 1) t)
        (rMatrixOp.ofSeries K (typeA 1) t typeA1_isFiniteType_and_isIndecomposable.1 [0])
        (Hadic.ribbonFormula K (ofSeries.antipode K (typeA 1) t)
          (rMatrixOp.ofSeries K (typeA 1) t typeA1_isFiniteType_and_isIndecomposable.1 [0])
          (((ofSeries.K K (typeA 1) t 0)⁻¹ : (ofSeries K (typeA 1) t)ˣ) :
            ofSeries K (typeA 1) t)) := by
    rintro _ rfl
    exact isRibbonElement_ribbonElement_typeA_one K typeA1_isFiniteType_and_isIndecomposable.1
  exact key _ (formConstant_halfForm K (typeA 1) (isFiniteType_typeA 1))

end FiniteTypeExamples

end RMatrixSanity

end UhComp.ofSeries

end QuantumGroup
