import Canon.AlgebraicTopology.Bordism.MadsenTillmann.Stable
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.l2Space

open Matrix InnerProductSpace Topology unitInterval SymmetryType

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.Bordism.MadsenTillmann.Stable

abbrev L2 : Type := lp (fun _ : ℕ => ℝ) 2

def oddFun (x : ℕ → ℝ) : ℕ → ℝ := fun k => if k % 2 = 1 then x (k / 2) else 0

theorem oddFun_odd (x : ℕ → ℝ) (i : ℕ) : oddFun x (2 * i + 1) = x i := by
  have h1 : (2 * i + 1) % 2 = 1 := by omega
  have h2 : (2 * i + 1) / 2 = i := by omega
  simp only [oddFun, h1, h2, ↓reduceIte]

theorem oddFun_even (x : ℕ → ℝ) (i : ℕ) : oddFun x (2 * i) = 0 := by
  have h1 : (2 * i) % 2 ≠ 1 := by omega
  simp only [oddFun, h1, ↓reduceIte]

theorem odd_injective : Function.Injective fun i : ℕ => 2 * i + 1 := fun a b h => by
  simp only at h; omega

theorem oddFun_eq_zero (x : ℕ → ℝ) {k : ℕ} (hk : k ∉ Set.range fun i : ℕ => 2 * i + 1) :
    oddFun x k = 0 := by
  have : k % 2 ≠ 1 := fun h => hk ⟨k / 2, show 2 * (k / 2) + 1 = k by omega⟩
  simp only [oddFun, this, ↓reduceIte]

theorem memℓp_oddFun (x : L2) : Memℓp (oddFun x) 2 := by
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  refine (memℓp_gen_iff h2).2 ((odd_injective.summable_iff fun k hk => ?_).1 ?_)
  · simp only [oddFun_eq_zero x hk, norm_zero, ENNReal.toReal_ofNat]; norm_num
  · have := (memℓp_gen_iff h2).1 x.2
    refine this.congr fun i => ?_
    simp only [Function.comp_apply, oddFun_odd]

def oddVec (x : L2) : L2 := ⟨oddFun x, memℓp_oddFun x⟩

theorem oddVec_apply (x : L2) (k : ℕ) : (oddVec x : ℕ → ℝ) k = oddFun x k := rfl

theorem inner_oddVec (x y : L2) : inner ℝ (oddVec x) (oddVec y) = inner ℝ x y := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine ((odd_injective.tsum_eq fun k hk => ?_).symm.trans ?_)
  · exact by_contra fun hr => hk (by
      change inner ℝ (oddFun x k) (oddFun y k) = 0
      rw [oddFun_eq_zero x hr, inner_zero_left])
  · refine tsum_congr fun i => ?_
    change inner ℝ (oddFun x (2 * i + 1)) (oddFun y (2 * i + 1)) = _
    rw [oddFun_odd, oddFun_odd]

def oddLin : L2 →ₗ[ℝ] L2 where
  toFun := oddVec
  map_add' x y := lp.ext <| funext fun k => by
    simp only [oddVec_apply, lp.coeFn_add, Pi.add_apply, oddFun]; split_ifs <;> simp
  map_smul' c x := lp.ext <| funext fun k => by
    simp only [oddVec_apply, lp.coeFn_smul, Pi.smul_apply, oddFun, smul_eq_mul,
      RingHom.id_apply]; split_ifs <;> simp

def oddIso : L2 →ₗᵢ[ℝ] L2 := oddLin.isometryOfInner inner_oddVec

theorem oddIso_apply (x : L2) (k : ℕ) : (oddIso x : ℕ → ℝ) k = oddFun x k := rfl

def ev (k : ℕ) : L2 := lp.single 2 k (1 : ℝ)

theorem inner_ev_right (x : L2) (k : ℕ) : inner ℝ x (ev k) = (x : ℕ → ℝ) k := by
  rw [ev, lp.inner_single_right]; simp

theorem orthonormal_ev : Orthonormal ℝ ev := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_ev_right, ev, lp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

theorem inner_oddIso_ev_even (x : L2) (i : ℕ) : inner ℝ (oddIso x) (ev (2 * i)) = 0 := by
  rw [inner_ev_right, oddIso_apply, oddFun_even]

theorem continuousOn_gramSchmidt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (n : Fin m) :
    ContinuousOn (fun f : Fin m → E => gramSchmidt ℝ f n) {f | LinearIndependent ℝ f} := by
  induction n using WellFoundedLT.induction with
  | _ n ih =>
    have heq : (fun f : Fin m → E => gramSchmidt ℝ f n) = fun f => f n - ∑ i ∈ Finset.Iio n,
        (inner ℝ (gramSchmidt ℝ f i) (f n) / ‖gramSchmidt ℝ f i‖ ^ 2) • gramSchmidt ℝ f i := by
      funext f
      have := gramSchmidt_def'' ℝ f n
      simp only [RCLike.ofReal_real_eq_id, id] at this
      exact eq_sub_of_add_eq this.symm
    rw [heq]
    refine (continuous_apply n).continuousOn.sub (continuousOn_finsetSum _ fun i hi => ?_)
    have hi' := ih i (Finset.mem_Iio.1 hi)
    exact ((hi'.inner (continuous_apply n).continuousOn).div (hi'.norm.pow 2)
      fun f hf => pow_ne_zero 2 (norm_ne_zero_iff.2 (gramSchmidt_ne_zero i hf))).smul hi'

theorem continuousOn_gramSchmidtNormed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} :
    ContinuousOn (fun f : Fin m → E => gramSchmidtNormed ℝ f) {f | LinearIndependent ℝ f} := by
  refine continuousOn_pi.2 fun n => ?_
  have h := continuousOn_gramSchmidt (E := E) n
  have heq : (fun f : Fin m → E => gramSchmidtNormed ℝ f n) =
      fun f => ‖gramSchmidt ℝ f n‖⁻¹ • gramSchmidt ℝ f n := by
    funext f; simp only [gramSchmidtNormed, RCLike.ofReal_real_eq_id, id]
  rw [heq]
  exact (h.norm.inv₀ fun f hf => norm_ne_zero_iff.2 (gramSchmidt_ne_zero n hf)).smul h

theorem gramSchmidtNormed_of_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} {f : Fin m → E} (hf : Orthonormal ℝ f) :
    gramSchmidtNormed ℝ f = f := by
  funext n
  rw [gramSchmidtNormed, gramSchmidt_of_orthogonal ℝ hf.2, hf.1 n]
  simp

abbrev Frame (m : ℕ) : Type := {B : Fin m → L2 // Orthonormal ℝ B}

def mix {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) (B : Fin m → L2) : Fin m → L2 :=
  fun j => ∑ i, G j i • B i

theorem mix_one {m : ℕ} (B : Fin m → L2) : mix 1 B = B := by
  funext j
  simp only [mix, one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

theorem mix_mix {m : ℕ} (G K : Matrix (Fin m) (Fin m) ℝ) (B : Fin m → L2) :
    mix G (mix K B) = mix (G * K) B := by
  funext j
  simp only [mix, mul_apply, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem inner_mix_left {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) (B : Fin m → L2) (j : Fin m)
    (v : L2) : inner ℝ (mix G B j) v = ∑ i, G j i * inner ℝ (B i) v := by
  simp only [mix, sum_inner, real_inner_smul_left]

theorem orthonormal_mix {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G * Gᵀ = 1)
    {B : Fin m → L2} (hB : Orthonormal ℝ B) : Orthonormal ℝ (mix G B) := by
  classical
  rw [orthonormal_iff_ite] at hB ⊢
  intro j k
  have : inner ℝ (mix G B j) (mix G B k) = (G * Gᵀ) j k := by
    rw [inner_mix_left]
    simp only [mix, inner_sum, real_inner_smul_right, hB, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_apply, transpose_apply]
  rw [this, hG, one_apply]

theorem continuous_mix {m : ℕ} {X : Type*} [TopologicalSpace X]
    {G : X → Matrix (Fin m) (Fin m) ℝ} {B : X → Fin m → L2} (hG : Continuous G)
    (hB : Continuous B) : Continuous fun x => mix (G x) (B x) :=
  continuous_pi fun j => continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp ((continuous_apply j).comp hG)).smul
      ((continuous_apply i).comp hB)

def evenFrame (m : ℕ) : Frame m :=
  ⟨fun j => ev (2 * j), orthonormal_ev.comp _ fun a b h => Fin.ext (by omega)⟩

def oddFrame (m : ℕ) : C(Frame m, Frame m) :=
  ⟨fun B => ⟨oddIso ∘ B.1, B.2.comp_linearIsometry oddIso⟩,
    (continuous_pi fun j => oddIso.continuous.comp ((continuous_apply j).comp
      continuous_subtype_val)).subtype_mk _⟩

theorem eq_zero_of_line_odd {t : ℝ} (ht : t ≤ 1) {y : L2}
    (h : (1 - t) • y + t • oddIso y = 0) : y = 0 := by
  have hk : ∀ k, (1 - t) * (y : ℕ → ℝ) k + t * oddFun y k = 0 := fun k => by
    have := congrArg (fun z : L2 => (z : ℕ → ℝ) k) h
    simpa only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      oddIso_apply, lp.coeFn_zero, Pi.zero_apply] using this
  refine lp.ext (funext fun k => ?_)
  rw [lp.coeFn_zero, Pi.zero_apply]
  rcases eq_or_lt_of_le ht with rfl | ht
  · simpa only [sub_self, zero_mul, one_mul, zero_add, oddFun_odd] using hk (2 * k + 1)
  · have hpos : 0 < 1 - t := by linarith
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have : oddFun y k = 0 := by
        unfold oddFun
        split_ifs with h1
        · exact ih _ (by omega)
        · rfl
      have := hk k
      rw [‹oddFun y k = 0›, mul_zero, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_left hpos.ne'

theorem linearIndependent_line_odd {m : ℕ} (B : Frame m) (t : I) :
    LinearIndependent ℝ fun j => (1 - (t : ℝ)) • B.1 j + (t : ℝ) • oddIso (B.1 j) := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  have hy : (1 - (t : ℝ)) • (∑ j, g j • B.1 j) + (t : ℝ) • oddIso (∑ j, g j • B.1 j) = 0 := by
    rw [← hg, map_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_add, smul_comm _ (g j), smul_comm _ (g j)]
  exact Fintype.linearIndependent_iff.1 B.2.linearIndependent g (eq_zero_of_line_odd t.2.2 hy)

theorem linearIndependent_line_even {m : ℕ} (B : Frame m) (t : I) :
    LinearIndependent ℝ fun j => (1 - (t : ℝ)) • oddIso (B.1 j) + (t : ℝ) • (evenFrame m).1 j := by
  refine Fintype.linearIndependent_iff.2 fun g hg j => ?_
  have hin := congrArg (fun z => inner ℝ z (ev (2 * j))) hg
  simp only [sum_inner, inner_add_left, real_inner_smul_left, inner_oddIso_ev_even, mul_zero,
    zero_add, inner_zero_left] at hin
  have he : ∀ i, inner ℝ ((evenFrame m).1 i) (ev (2 * j)) = if i = j then 1 else 0 := fun i => by
    classical
    have := (orthonormal_iff_ite.1 (evenFrame m).2) i j
    exact this
  simp only [he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at hin
  rcases eq_or_ne (t : ℝ) 0 with h0 | h0
  · have hg' : ∑ i, g i • B.1 i = 0 := by
      have : oddIso (∑ i, g i • B.1 i) = 0 := by
        rw [← hg, h0, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, sub_zero, one_smul, zero_smul, add_zero]
      exact (map_eq_zero_iff oddIso oddIso.injective).1 this
    exact Fintype.linearIndependent_iff.1 B.2.linearIndependent g hg' j
  · have h2 : (t : ℝ) * g j = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_left h0

def gsFrame {m : ℕ} (f : Fin m → L2) (hf : LinearIndependent ℝ f) : Frame m :=
  ⟨gramSchmidtNormed ℝ f, gramSchmidtNormed_orthonormal hf⟩

def lineOdd {m : ℕ} (p : I × Frame m) : Fin m → L2 :=
  fun j => (1 - (p.1 : ℝ)) • p.2.1 j + (p.1 : ℝ) • oddIso (p.2.1 j)

def lineEven {m : ℕ} (p : I × Frame m) : Fin m → L2 :=
  fun j => (1 - (p.1 : ℝ)) • oddIso (p.2.1 j) + (p.1 : ℝ) • (evenFrame m).1 j

theorem continuous_lineOdd (m : ℕ) : Continuous (lineOdd (m := m)) := by
  refine continuous_pi fun j => ?_
  have hB : Continuous fun p : I × Frame m => p.2.1 j :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
  have ht : Continuous fun p : I × Frame m => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  exact ((continuous_const.sub ht).smul hB).add (ht.smul (oddIso.continuous.comp hB))

theorem continuous_lineEven (m : ℕ) : Continuous (lineEven (m := m)) := by
  refine continuous_pi fun j => ?_
  have hB : Continuous fun p : I × Frame m => p.2.1 j :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
  have ht : Continuous fun p : I × Frame m => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  exact ((continuous_const.sub ht).smul (oddIso.continuous.comp hB)).add
    (ht.smul continuous_const)

theorem continuous_gsFrame {m : ℕ} {X : Type*} [TopologicalSpace X] {f : X → Fin m → L2}
    (hf : Continuous f) (hli : ∀ x, LinearIndependent ℝ (f x)) :
    Continuous fun x => gsFrame (f x) (hli x) :=
  (continuousOn_gramSchmidtNormed.comp_continuous hf hli).subtype_mk _

theorem gsFrame_of_orthonormal {m : ℕ} (B : Frame m) (f : Fin m → L2) (hf : f = B.1)
    (hli : LinearIndependent ℝ f) : gsFrame f hli = B := by
  subst hf; exact Subtype.ext (gramSchmidtNormed_of_orthonormal B.2)

def homotopyOdd (m : ℕ) : ContinuousMap.Homotopy (ContinuousMap.id (Frame m)) (oddFrame m) where
  toFun p := gsFrame (lineOdd p) (linearIndependent_line_odd p.2 p.1)
  continuous_toFun := continuous_gsFrame (continuous_lineOdd m) _
  map_zero_left B := gsFrame_of_orthonormal B _ (funext fun j => by
    simp only [lineOdd, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]) _
  map_one_left B := gsFrame_of_orthonormal (oddFrame m B) _ (funext fun j => by
    simp only [lineOdd, Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]; rfl) _

def homotopyEven (m : ℕ) :
    ContinuousMap.Homotopy (oddFrame m) (ContinuousMap.const _ (evenFrame m)) where
  toFun p := gsFrame (lineEven p) (linearIndependent_line_even p.2 p.1)
  continuous_toFun := continuous_gsFrame (continuous_lineEven m) _
  map_zero_left B := gsFrame_of_orthonormal (oddFrame m B) _ (funext fun j => by
    simp only [lineEven, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]; rfl) _
  map_one_left B := gsFrame_of_orthonormal (evenFrame m) _ (funext fun j => by
    simp only [lineEven, Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]) _

theorem contractibleSpace_frame (m : ℕ) : ContractibleSpace (Frame m) :=
  (contractible_iff_id_nullhomotopic _).2
    ⟨evenFrame m, (ContinuousMap.Homotopic.trans ⟨homotopyOdd m⟩ ⟨homotopyEven m⟩)⟩

theorem locallyTrivial_of_slice {G E : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E]
    (W : Set E) (hW : IsOpen W) (hWs : ∀ (g : G) {x : E}, x ∈ W → g • x ∈ W)
    (sl : W → G) (hsl : Continuous sl)
    (hslg : ∀ (g : G) (w : W), sl ⟨g • w.1, hWs g w.2⟩ = g * sl w) {x : E} (hx : x ∈ W) :
    ∃ U : Set (Quotient (MulAction.orbitRel G E)), IsOpen U ∧ Quotient.mk _ x ∈ U ∧
    ∃ s : C(U, E), (∀ u, Quotient.mk _ (s u) = u.1) ∧
      IsOpenEmbedding fun p : U × G => p.2 • s p.1 := by
  let π : E → Quotient (MulAction.orbitRel G E) := Quotient.mk _
  have hπo : IsOpenQuotientMap π := MulAction.isOpenQuotientMap_quotientMk
  have hπ : ∀ (g : G) (y : E), π (g • y) = π y := fun g y => Quotient.sound ⟨g, rfl⟩
  let U := π '' W
  have hpre : π ⁻¹' U = W := by
    ext y
    refine ⟨fun ⟨w, hw, hwy⟩ => ?_, fun hy => ⟨y, hy, rfl⟩⟩
    obtain ⟨g, hg⟩ : w ∈ MulAction.orbit G y := Quotient.exact hwy
    have : y = g⁻¹ • w := by rw [← hg, inv_smul_smul]
    exact this ▸ hWs _ hw
  have hUo : IsOpen U := hπo.isOpenMap W hW
  let q : π ⁻¹' U → U := U.restrictPreimage π
  let qc : C(π ⁻¹' U, U) := ⟨q, (hπo.isQuotientMap.restrictPreimage_isOpen hUo).continuous⟩
  have hq : IsQuotientMap qc := hπo.isQuotientMap.restrictPreimage_isOpen hUo
  let sl' : π ⁻¹' U → G := fun y => sl ⟨y.1, hpre ▸ y.2⟩
  have hsl' : Continuous sl' := hsl.comp (continuous_inclusion hpre.le)
  have hsl'g : ∀ (g : G) (y : π ⁻¹' U) (h), sl' ⟨g • y.1, h⟩ = g * sl' y :=
    fun g y _ => hslg g ⟨y.1, hpre ▸ y.2⟩
  let r : C(π ⁻¹' U, E) := ⟨fun y => (sl' y)⁻¹ • y.1, hsl'.inv.smul continuous_subtype_val⟩
  have hr : Function.FactorsThrough r qc := fun a b hab => by
    have hab' : π a.1 = π b.1 := congrArg Subtype.val hab
    obtain ⟨g, hg⟩ : a.1 ∈ MulAction.orbit G b.1 := Quotient.exact hab'
    have ha : a = ⟨g • b.1, by rw [show g • b.1 = a.1 from hg]; exact a.2⟩ := Subtype.ext hg.symm
    change (sl' a)⁻¹ • a.1 = (sl' b)⁻¹ • b.1
    rw [ha, hsl'g, _root_.mul_inv_rev, mul_smul, inv_smul_smul]
  let s : C(U, E) := hq.lift r hr
  have hs : ∀ y, s (qc y) = (sl' y)⁻¹ • y.1 := fun y =>
    DFunLike.congr_fun (hq.lift_comp r hr) y
  have hsU : ∀ u : U, π (s u) = u.1 := fun u => by
    obtain ⟨y, rfl⟩ := hq.surjective u
    rw [hs, hπ]; rfl
  have hmem : ∀ p : U × G, p.2 • s p.1 ∈ π ⁻¹' U := fun p => by
    change π (p.2 • s p.1) ∈ U
    rw [hπ, hsU]; exact p.1.2
  have hsls : ∀ u : U, sl' ⟨s u, by rw [Set.mem_preimage, hsU]; exact u.2⟩ = 1 := fun u => by
    obtain ⟨y, rfl⟩ := hq.surjective u
    have h1 : (⟨s (qc y), by rw [Set.mem_preimage, hsU]; exact (qc y).2⟩ : π ⁻¹' U) =
        ⟨(sl' y)⁻¹ • y.1, by rw [← hs, Set.mem_preimage, hsU]; exact (qc y).2⟩ :=
      Subtype.ext (hs y)
    rw [h1, hsl'g, inv_mul_cancel]
  let Ψ : U × G ≃ₜ π ⁻¹' U :=
    { toFun := fun p => ⟨p.2 • s p.1, hmem p⟩
      invFun := fun y => (qc y, sl' y)
      left_inv := fun p => by
        refine Prod.ext (Subtype.ext ?_) ?_
        · change π (p.2 • s p.1) = p.1.1
          rw [hπ, hsU]
        · change sl' ⟨p.2 • s p.1, hmem p⟩ = p.2
          have := hsl'g p.2 ⟨s p.1, by rw [Set.mem_preimage, hsU]; exact p.1.2⟩ (hmem p)
          rw [this, hsls, mul_one]
      right_inv := fun y => Subtype.ext (by
        change sl' y • s (qc y) = y.1
        rw [hs, smul_inv_smul])
      continuous_toFun := (continuous_snd.smul (s.continuous.comp continuous_fst)).subtype_mk _
      continuous_invFun := hq.continuous.prodMk hsl' }
  refine ⟨U, hUo, ⟨x, hx, rfl⟩, s, hsU, ?_⟩
  exact (hUo.preimage hπo.continuous).isOpenEmbedding_subtypeVal.comp Ψ.isOpenEmbedding

instance orthogonalGroup.isTopologicalGroup (m : ℕ) :
    IsTopologicalGroup (orthogonalGroup (Fin m) ℝ) where
  continuous_mul := continuous_induced_rng.2
    ((continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd))
  continuous_inv := continuous_induced_rng.2 continuous_subtype_val.matrix_conjTranspose

instance orthogonalGroup.compactSpace (m : ℕ) : CompactSpace (orthogonalGroup (Fin m) ℝ) := by
  have hc : IsClosed (orthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ)) := by
    have e : (orthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ)) =
        (fun A : Matrix (Fin m) (Fin m) ℝ => Aᵀ * A) ⁻¹' {1} :=
      Set.ext fun _ => mem_orthogonalGroup_iff' (Fin m) ℝ
    rw [e]
    exact isClosed_singleton.preimage (by fun_prop)
  have hb : (orthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ)) ⊆
      Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1 := by
    intro A hA i _ j _
    have h := congrFun (congrFun ((mem_orthogonalGroup_iff' (Fin m) ℝ).1 hA) j) j
    simp only [mul_apply, transpose_apply, one_apply_eq] at h
    have hle : A i j * A i j ≤ 1 := h ▸ Finset.single_le_sum
      (f := fun k => A k j * A k j) (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
    exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 hle)
  exact isCompact_iff_compactSpace.1 ((isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_Icc).of_isClosed_subset hc hb)

theorem orthogonal_mul_transpose {m : ℕ} (h : orthogonalGroup (Fin m) ℝ) :
    (h : Matrix (Fin m) (Fin m) ℝ) * (h : Matrix (Fin m) (Fin m) ℝ)ᵀ = 1 :=
  (mem_orthogonalGroup_iff _ _).1 h.2

theorem isUnit_det_orthogonal {m : ℕ} (h : orthogonalGroup (Fin m) ℝ) :
    IsUnit (h : Matrix (Fin m) (Fin m) ℝ).det := by
  have := congrArg det (orthogonal_mul_transpose h)
  rw [det_mul, det_transpose, det_one] at this
  exact isUnit_iff_ne_zero.2 fun h0 => by rw [h0, zero_mul] at this; exact zero_ne_one this

instance frameAction (m : ℕ) : MulAction (orthogonalGroup (Fin m) ℝ) (Frame m) where
  smul h B := ⟨mix h B.1, orthonormal_mix (orthogonal_mul_transpose h) B.2⟩
  one_smul B := Subtype.ext (mix_one B.1)
  mul_smul _ _ B := Subtype.ext (mix_mix _ _ B.1).symm

theorem frame_smul_val {m : ℕ} (h : orthogonalGroup (Fin m) ℝ) (B : Frame m) :
    (h • B).1 = mix h B.1 := rfl

instance frameContinuousSMul (m : ℕ) : ContinuousSMul (orthogonalGroup (Fin m) ℝ) (Frame m) :=
  ⟨(continuous_mix (continuous_subtype_val.comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

theorem inner_mix_frame {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) (B : Frame m) (j k : Fin m) :
    inner ℝ (mix G B.1 j) (B.1 k) = G j k := by
  classical
  rw [inner_mix_left]
  simp only [orthonormal_iff_ite.1 B.2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

theorem frame_free {m : ℕ} (h : orthogonalGroup (Fin m) ℝ) (B : Frame m) (hB : h • B = B) :
    h = 1 := by
  classical
  refine Subtype.ext (Matrix.ext fun j k => ?_)
  have h1 := inner_mix_frame (h : Matrix (Fin m) (Fin m) ℝ) B j k
  rw [← frame_smul_val, hB, orthonormal_iff_ite.1 B.2] at h1
  rw [← h1]; rfl

def gram {m : ℕ} (A : Frame m) (B : Fin m → L2) : Matrix (Fin m) (Fin m) ℝ :=
  of fun j i => inner ℝ (B j) (A.1 i)

theorem gram_mix {m : ℕ} (A : Frame m) (G : Matrix (Fin m) (Fin m) ℝ) (B : Fin m → L2) :
    gram A (mix G B) = G * gram A B := by
  ext j i
  simp only [gram, of_apply, inner_mix_left, mul_apply]

theorem continuous_gram {m : ℕ} (A : Frame m) : Continuous (gram A) :=
  continuous_pi fun j => continuous_pi fun i => by
    simp only [gram, of_apply]; exact (continuous_apply j).inner continuous_const

theorem linearIndependent_mix {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ} (hK : IsUnit K.det)
    {B : Fin m → L2} (hB : LinearIndependent ℝ B) : LinearIndependent ℝ (mix K B) := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  have h1 : ∑ i, (g ᵥ* K) i • B i = 0 := by
    rw [← hg]
    simp only [mix, vecMul, dotProduct, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have h2 : g ᵥ* K = 0 := funext (Fintype.linearIndependent_iff.1 hB _ h1)
  have h3 : g = (g ᵥ* K) ᵥ* K⁻¹ := by
    rw [vecMul_vecMul, mul_nonsing_inv _ hK, vecMul_one]
  intro i
  rw [h3, h2, zero_vecMul]; rfl

theorem mul_transpose_coeff {m : ℕ} {u w : Fin m → L2} (hu : Orthonormal ℝ u)
    (hw : Orthonormal ℝ w) (hspan : ∀ j, w j ∈ Submodule.span ℝ (Set.range u)) :
    (of fun j i => inner ℝ (w j) (u i)) * (of fun j i => inner ℝ (w j) (u i))ᵀ = 1 := by
  classical
  have hexp : ∀ j, w j = ∑ i, inner ℝ (w j) (u i) • u i := fun j => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hspan j)
    have hci : ∀ i, inner ℝ (w j) (u i) = c i := fun i => by
      rw [← hc, hu.inner_left_fintype]; simp
    calc w j = ∑ i, c i • u i := hc.symm
      _ = _ := Finset.sum_congr rfl fun i _ => by rw [hci]
  ext j k
  have := (orthonormal_iff_ite.1 hw) j k
  rw [hexp j, sum_inner] at this
  simp only [real_inner_smul_left] at this
  rw [mul_apply, one_apply, ← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [of_apply, transpose_apply, real_inner_comm (u i) (w k)]

def nearFrames {m : ℕ} (A : Frame m) : Set (Frame m) := {B | IsUnit (gram A B.1).det}

theorem isOpen_nearFrames {m : ℕ} (A : Frame m) : IsOpen (nearFrames A) := by
  have : nearFrames A = (fun B : Frame m => (gram A B.1).det) ⁻¹' {0}ᶜ := by
    ext B; simp [nearFrames, isUnit_iff_ne_zero]
  rw [this]
  exact isOpen_compl_singleton.preimage
    ((continuous_gram A).comp continuous_subtype_val).matrix_det

theorem nearFrames_smul {m : ℕ} (A : Frame m) (h : orthogonalGroup (Fin m) ℝ) {B : Frame m}
    (hB : B ∈ nearFrames A) : h • B ∈ nearFrames A := by
  change IsUnit (gram A (mix h B.1)).det
  rw [gram_mix, det_mul]
  exact (isUnit_det_orthogonal h).mul hB

theorem self_mem_nearFrames {m : ℕ} (A : Frame m) : A ∈ nearFrames A := by
  classical
  have : gram A A.1 = 1 := by
    ext j i; simp only [gram, of_apply, orthonormal_iff_ite.1 A.2, one_apply]
  change IsUnit (gram A A.1).det
  rw [this, det_one]; exact isUnit_one

theorem li_invMix {m : ℕ} (A : Frame m) (B : nearFrames A) :
    LinearIndependent ℝ (mix (gram A B.1.1)⁻¹ B.1.1) :=
  linearIndependent_mix (isUnit_nonsing_inv_det _ B.2) B.1.2.linearIndependent

def slFrame {m : ℕ} (A : Frame m) (B : nearFrames A) : Fin m → L2 :=
  gramSchmidtNormed ℝ (mix (gram A B.1.1)⁻¹ B.1.1)

theorem mem_span_slFrame {m : ℕ} (A : Frame m) (B : nearFrames A) (j : Fin m) :
    B.1.1 j ∈ Submodule.span ℝ (Set.range (slFrame A B)) := by
  rw [slFrame, span_gramSchmidtNormed_range, span_gramSchmidt]
  have hB : B.1.1 = mix (gram A B.1.1) (mix (gram A B.1.1)⁻¹ B.1.1) := by
    rw [mix_mix, mul_nonsing_inv _ B.2, mix_one]
  rw [show B.1.1 j = mix (gram A B.1.1) (mix (gram A B.1.1)⁻¹ B.1.1) j from congrFun hB j]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

def slMat {m : ℕ} (A : Frame m) (B : nearFrames A) : Matrix (Fin m) (Fin m) ℝ :=
  of fun j i => inner ℝ (B.1.1 j) (slFrame A B i)

def slO {m : ℕ} (A : Frame m) (B : nearFrames A) : orthogonalGroup (Fin m) ℝ :=
  ⟨slMat A B, (mem_orthogonalGroup_iff _ _).2 (mul_transpose_coeff
    (gramSchmidtNormed_orthonormal (li_invMix A B)) B.1.2 (mem_span_slFrame A B))⟩

theorem continuous_slO {m : ℕ} (A : Frame m) : Continuous (slO A) := by
  have hg : Continuous fun B : nearFrames A => gram A B.1.1 :=
    (continuous_gram A).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hB : Continuous fun B : nearFrames A => B.1.1 :=
    continuous_subtype_val.comp continuous_subtype_val
  have hinv : Continuous fun B : nearFrames A => (gram A B.1.1)⁻¹ :=
    continuous_iff_continuousAt.2 fun B => by
      have h : ContinuousAt Ring.inverse (gram A B.1.1).det :=
        NormedRing.inverse_continuousAt B.2.unit
      exact ContinuousAt.comp (f := fun B : nearFrames A => gram A B.1.1)
        (continuousAt_matrix_inv _ h) hg.continuousAt
  have hF : Continuous (slFrame A) :=
    continuousOn_gramSchmidtNormed.comp_continuous (continuous_mix hinv hB) (li_invMix A)
  refine continuous_induced_rng.2 (continuous_pi fun j => continuous_pi fun i => ?_)
  exact ((continuous_apply j).comp hB).inner ((continuous_apply i).comp hF)

theorem slO_smul {m : ℕ} (A : Frame m) (h : orthogonalGroup (Fin m) ℝ) (B : nearFrames A) :
    slO A ⟨h • B.1, nearFrames_smul A h B.2⟩ = h * slO A B := by
  have hF : slFrame A ⟨h • B.1, nearFrames_smul A h B.2⟩ = slFrame A B := by
    unfold slFrame
    congr 1
    change mix (gram A (mix h B.1.1))⁻¹ (mix h B.1.1) = _
    rw [gram_mix, Matrix.mul_inv_rev, mix_mix, Matrix.mul_assoc,
      nonsing_inv_mul _ (isUnit_det_orthogonal h), Matrix.mul_one]
  refine Subtype.ext (Matrix.ext fun j i => ?_)
  change inner ℝ (mix h B.1.1 j) (slFrame A ⟨h • B.1, _⟩ i) =
    ((h : Matrix (Fin m) (Fin m) ℝ) * slMat A B) j i
  rw [hF, inner_mix_left, mul_apply]
  rfl

theorem stabilize_apply_castSucc_last {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (i : Fin k) :
    Matrix.stabilize 1 A i.castSucc (Fin.last k) = 0 := by
  simp [Matrix.stabilize]

theorem stabilize_apply_last_castSucc {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (j : Fin k) :
    Matrix.stabilize 1 A (Fin.last k) j.castSucc = 0 := by
  simp [Matrix.stabilize]

theorem stabilize_apply_castSucc {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
    Matrix.stabilize 1 A i.castSucc j.castSucc = A i j := by
  simp [Matrix.stabilize]

theorem stabilize_apply_last {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    Matrix.stabilize 1 A (Fin.last k) (Fin.last k) = 1 := by
  simp [Matrix.stabilize]

theorem inner_oddIso_ev_zero (x : L2) : inner ℝ (oddIso x) (ev 0) = 0 := by
  simpa only [mul_zero] using inner_oddIso_ev_even x 0

theorem orthonormal_next {m : ℕ} (B : Frame m) :
    Orthonormal ℝ (Fin.snoc (α := fun _ => L2) (oddIso ∘ B.1) (ev 0)) := by
  classical
  have hB := orthonormal_iff_ite.1 (B.2.comp_linearIsometry oddIso)
  have he := orthonormal_iff_ite.1 orthonormal_ev
  rw [orthonormal_iff_ite]
  intro i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simpa only [Fin.snoc_last, if_true] using he 0 0
    | cast j =>
      rw [Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply, real_inner_comm,
        inner_oddIso_ev_zero,
        if_neg (Fin.castSucc_ne_last j).symm]
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply, inner_oddIso_ev_zero,
        if_neg (Fin.castSucc_ne_last i)]
    | cast j =>
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hB i j]
      simp only [Fin.castSucc_inj]

def nextFrame (m : ℕ) : C(Frame m, Frame (m + 1)) :=
  ⟨fun B => ⟨Fin.snoc (α := fun _ => L2) (oddIso ∘ B.1) (ev 0), orthonormal_next B⟩,
    (Continuous.finSnoc (A := fun _ => L2) (continuous_pi fun j =>
      oddIso.continuous.comp ((continuous_apply j).comp continuous_subtype_val))
      continuous_const).subtype_mk _⟩

theorem nextFrame_smul (m : ℕ) (h : orthogonalGroup (Fin m) ℝ) (B : Frame m) :
    nextFrame m (h • B) = orthogonalGroup.stabilize m h • nextFrame m B := by
  refine Subtype.ext (funext fun j => ?_)
  change Fin.snoc (α := fun _ => L2) (oddIso ∘ mix h B.1) (ev 0) j =
    mix (Matrix.stabilize 1 (h : Matrix (Fin m) (Fin m) ℝ))
      (Fin.snoc (α := fun _ => L2) (oddIso ∘ B.1) (ev 0)) j
  induction j using Fin.lastCases with
  | last =>
    simp only [mix, Fin.sum_univ_castSucc, stabilize_apply_last_castSucc, stabilize_apply_last,
      Fin.snoc_last, zero_smul, Finset.sum_const_zero, one_smul, zero_add]
  | cast j =>
    simp only [mix, Fin.sum_univ_castSucc, stabilize_apply_castSucc,
      stabilize_apply_castSucc_last, Fin.snoc_castSucc, Fin.snoc_last, zero_smul, add_zero,
      Function.comp_apply, map_sum, map_smul]

abbrev invTwo : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero

attribute [local instance] invTwo

open CliffordAlgebra

abbrev Qn (n : ℕ) := QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (1 : ℝ)

theorem ιInv_ι {n : ℕ} (w : Fin n → ℝ) :
    ExteriorAlgebra.ιInv (CliffordAlgebra.equivExterior (Qn n) (CliffordAlgebra.ι (Qn n) w)) =
      w := by
  show ExteriorAlgebra.ιInv (CliffordAlgebra.changeForm
    CliffordAlgebra.changeForm.associated_neg_proof (CliffordAlgebra.ι (Qn n) w)) = w
  rw [CliffordAlgebra.changeForm_ι]; exact ExteriorAlgebra.ι_leftInverse w

def minusOneN (n : ℕ) : pinPlus n := ⟨-1, Subgroup.subset_closure (Or.inl rfl)⟩

theorem minusOneN_mem_spinOfPinPlus (n : ℕ) : minusOneN n ∈ spinOfPinPlus n :=
  Units.ext (show CliffordAlgebra.involute (-1 : CliffordAlgebra (Qn n)) = -1 by
    rw [map_neg, map_one])

theorem involute_eq_or_of_mem_pinPlus {n : ℕ} (x : (CliffordAlgebra (Qn n))ˣ)
    (hx : x ∈ pinPlus n) :
    CliffordAlgebra.involute (x : CliffordAlgebra (Qn n)) = x ∨
      CliffordAlgebra.involute (x : CliffordAlgebra (Qn n)) = -x :=
  (Subgroup.closure_le (signedUnits (Qn n))).mpr (by
    rintro u (rfl | ⟨v, hv, -⟩)
    · exact Or.inl (by rw [Units.val_neg, Units.val_one, map_neg, map_one])
    · exact Or.inr (by rw [hv, CliffordAlgebra.involute_ι])) hx

theorem clifford_one_comm (w : Fin 1 → ℝ) (a : CliffordAlgebra (Qn 1)) :
    a * CliffordAlgebra.ι (Qn 1) w = CliffordAlgebra.ι (Qn 1) w * a := by
  have key : ∀ v : Fin 1 → ℝ, CliffordAlgebra.ι (Qn 1) v =
      v 0 • CliffordAlgebra.ι (Qn 1) (Pi.single 0 1) := fun v => by
    rw [← map_smul]; congr 1; ext i; fin_cases i; simp
  induction a using CliffordAlgebra.induction with
  | algebraMap r => exact Algebra.commutes r _
  | ι v => rw [key v, key w, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (v 0)]
  | mul a b ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => rw [add_mul, mul_add, ha, hb]

theorem pinPlusCover_spin_one (z : spinOfPinPlus 1) : pinPlusCover 1 z = 1 := by
  refine Subtype.ext ?_
  ext i j
  have hz : CliffordAlgebra.involute (((z : pinPlus 1) : (CliffordAlgebra (Qn 1))ˣ) :
      CliffordAlgebra (Qn 1)) = (((z : pinPlus 1) : (CliffordAlgebra (Qn 1))ˣ) :
      CliffordAlgebra (Qn 1)) := congrArg Units.val z.2
  change ExteriorAlgebra.ιInv (CliffordAlgebra.equivExterior (Qn 1)
    (CliffordAlgebra.involute (((z : pinPlus 1) : (CliffordAlgebra (Qn 1))ˣ) :
      CliffordAlgebra (Qn 1)) * CliffordAlgebra.ι (Qn 1) (Pi.single j 1) *
      ((((z : pinPlus 1) : (CliffordAlgebra (Qn 1))ˣ)⁻¹ : (CliffordAlgebra (Qn 1))ˣ) :
        CliffordAlgebra (Qn 1)))) i = _
  rw [hz, clifford_one_comm, mul_assoc, Units.mul_inv, mul_one, ιInv_ι]
  obtain rfl : i = j := Subsingleton.elim i j
  simp

theorem int_unit_mul_self (u : ℤˣ) : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

def sgnO : ℤˣ →* orthogonalGroup (Fin 1) ℝ where
  toFun u := ⟨((u : ℤ) : ℝ) • 1, (mem_orthogonalGroup_iff _ _).2 (by
    rw [transpose_smul, transpose_one, smul_mul_smul_comm, Matrix.one_mul, int_unit_mul_self,
      one_smul])⟩
  map_one' := Subtype.ext (by simp)
  map_mul' u v := Subtype.ext (by
    change (((u * v : ℤˣ) : ℤ) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      ((((u : ℤ) : ℝ) • 1) * (((v : ℤ) : ℝ) • 1) : Matrix (Fin 1) (Fin 1) ℝ)
    rw [smul_mul_smul_comm, Matrix.one_mul, Units.val_mul, Int.cast_mul])

theorem sgnO_injective : Function.Injective sgnO := fun u v h => by
  have h1 := congrArg (fun g : orthogonalGroup (Fin 1) ℝ => (g : Matrix (Fin 1) (Fin 1) ℝ) 0 0) h
  change (((u : ℤ) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 =
    (((v : ℤ) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 at h1
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Int.cast_inj] at h1
  exact Units.ext h1

instance signAction : MulAction ℤˣ (Frame 1) := MulAction.compHom _ sgnO

theorem sign_smul_def (u : ℤˣ) (B : Frame 1) : u • B = sgnO u • B := rfl

instance signContinuousSMul : ContinuousSMul ℤˣ (Frame 1) where
  continuous_smul := by
    have h : Continuous fun p : ℤˣ × Frame 1 => sgnO p.1 • p.2 :=
      (continuous_smul (M := orthogonalGroup (Fin 1) ℝ) (X := Frame 1)).comp
        ((continuous_of_discreteTopology.comp continuous_fst).prodMk continuous_snd)
    exact h

theorem sign_free (u : ℤˣ) (B : Frame 1) (hB : u • B = B) : u = 1 :=
  sgnO_injective ((frame_free _ B hB).trans sgnO.map_one.symm)

theorem inner_sign_smul (u : ℤˣ) (B : Frame 1) (v : L2) :
    inner ℝ ((u • B).1 0) v = ((u : ℤ) : ℝ) * inner ℝ (B.1 0) v := by
  rw [sign_smul_def, frame_smul_val, inner_mix_left, Fin.sum_univ_one]
  change (((u : ℤ) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 * _ = _
  simp

def nearSphere (A : Frame 1) : Set (Frame 1) := {B | inner ℝ (B.1 0) (A.1 0) ≠ 0}

theorem continuous_innerA (A : Frame 1) : Continuous fun B : Frame 1 => inner ℝ (B.1 0) (A.1 0) :=
  ((continuous_apply 0).comp continuous_subtype_val).inner continuous_const

theorem nearSphere_smul (A : Frame 1) (u : ℤˣ) {B : Frame 1} (hB : B ∈ nearSphere A) :
    u • B ∈ nearSphere A := by
  change inner ℝ ((u • B).1 0) (A.1 0) ≠ 0
  rw [inner_sign_smul]
  exact mul_ne_zero (fun h => by simpa [h] using int_unit_mul_self u) hB

def signNear (A : Frame 1) (B : nearSphere A) : ℤˣ :=
  if 0 < inner ℝ (B.1.1 0) (A.1 0) then 1 else -1

theorem continuous_signNear (A : Frame 1) : Continuous (signNear A) := by
  have hc : Continuous fun B : nearSphere A => inner ℝ (B.1.1 0) (A.1 0) :=
    (continuous_innerA A).comp continuous_subtype_val
  refine continuous_discrete_rng.2 fun y => ?_
  rcases Int.units_eq_one_or y with rfl | rfl
  · convert isOpen_lt (continuous_const : Continuous fun _ : nearSphere A => (0 : ℝ)) hc using 1
    ext B
    simp only [signNear, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    split_ifs with h <;> simp [h]
  · convert isOpen_lt hc (continuous_const : Continuous fun _ : nearSphere A => (0 : ℝ)) using 1
    ext B
    simp only [signNear, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    have hne : inner ℝ (B.1.1 0) (A.1 0) ≠ 0 := B.2
    split_ifs with h
    · simp only [(by decide : (1 : ℤˣ) ≠ -1), false_iff, not_lt]; exact h.le
    · simp only [true_iff]; exact lt_of_le_of_ne (not_lt.1 h) hne

theorem signNear_smul (A : Frame 1) (u : ℤˣ) (B : nearSphere A) :
    signNear A ⟨u • B.1, nearSphere_smul A u B.2⟩ = u * signNear A B := by
  have hne : inner ℝ (B.1.1 0) (A.1 0) ≠ 0 := B.2
  unfold signNear
  change (if 0 < inner ℝ ((u • B.1).1 0) (A.1 0) then (1 : ℤˣ) else -1) = _
  rw [inner_sign_smul]
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      Left.neg_pos_iff]
    split_ifs with h1 h2 h2
    · exact absurd h2 (not_lt.2 h1.le)
    · simp
    · simp
    · exact absurd (lt_of_le_of_ne (not_lt.1 h1) hne.symm) h2

theorem self_mem_nearSphere (A : Frame 1) : A ∈ nearSphere A := by
  change inner ℝ (A.1 0) (A.1 0) ≠ 0
  rw [real_inner_self_eq_norm_sq, A.2.1 0]; norm_num

def signExtended : ExtendedSymmetryGroup (1 : Unit →* orthogonalGroup (Fin 1) ℝ) ℤˣ where
  isTopologicalGroup := inferInstance
  j := 1
  isEmbedding_j := IsEmbedding.of_subsingleton _
  ρhat := (MonoidHom.id ℤˣ).prod sgnO
  continuous_ρhat := continuous_of_discreteTopology
  ρhat_j _ := by simp
  mem_range_j_iff x := ⟨by rintro ⟨_, rfl⟩; rfl, fun hx => ⟨(), hx.symm⟩⟩
  γ := -1
  γ_mul_self := Int.units_mul_self _
  ρhat_γ := ⟨Pi.single 0 1, by simp, rfl, by
    change (((-1 : ℤˣ) : ℤ) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) = _
    ext i j; fin_cases i; fin_cases j; simp [vecMulVec]; norm_num⟩
  conj_ker _ _ := by simp
  spinLift := 1
  ρ_spinLift z := (pinPlusCover_spin_one z).symm
  conj_pinPullback ξ _ h x _ := by
    let f := Units.map (CliffordAlgebra.involute : CliffordAlgebra (Qn 1) →ₐ[ℝ] _).toMonoidHom
    have hs (u : pinPlus 1) : f u = u ∨ f u = -u :=
      (involute_eq_or_of_mem_pinPlus _ u.2).imp Units.ext
        (fun h => Units.ext (by rw [Units.val_neg]; exact h))
    let c : pinPlus 1 := ξ * x * ξ⁻¹ * x⁻¹
    have hc : c ∈ spinOfPinPlus 1 := by
      change f ((ξ * x * ξ⁻¹ * x⁻¹ : pinPlus 1) : (CliffordAlgebra (Qn 1))ˣ) = _
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
      rcases hs ξ with h1 | h1 <;> rcases hs x with h2 | h2 <;>
        simp only [h1, h2, neg_mul, mul_neg, inv_neg, neg_neg, Subgroup.coe_subtype, c,
          Subgroup.coe_mul, Subgroup.coe_inv]
    rcases involute_eq_or_of_mem_pinPlus _ x.2 with hx | hx
    · exact ⟨⟨c, hc⟩, by simp only [c, Subgroup.coe_mul, Units.val_mul, hx], by simp⟩
    · refine ⟨⟨minusOneN 1 * c, mul_mem (minusOneN_mem_spinOfPinPlus _) hc⟩, ?_, by simp⟩
      simp only [c, minusOneN, Subgroup.coe_mul, Units.val_mul, Units.val_neg, hx, neg_mul,
        mul_neg, one_mul]

end QT.Witnesses.AlgebraicTopology.Bordism.MadsenTillmann.Stable
