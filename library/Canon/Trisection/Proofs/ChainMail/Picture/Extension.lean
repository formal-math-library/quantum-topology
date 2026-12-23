/-
Extending a map of tori with meridional angle over the solid tori, linear near the core.
-/
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.ArchWindow
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# Extending a map of the boundary torus over the solid torus

A map of the torus that turns the meridional angle by a constant and is injective and increasing
on each longitude is, when it has degree zero along one meridian, the rotation by a continuous
angle, and tapering this angle extends it to a bijection of the solid torus that is linear near
the core.

## Main results

* `HandleCalculus.ChainMail.exists_periodicLift`
* `HandleCalculus.ChainMail.exists_angleShift`
* `HandleCalculus.ChainMail.exists_coreExtension`
-/

open Set Function Topology
open scoped Real
open Canon.Manifold.CollaredDisc (direction)

noncomputable section

namespace HandleCalculus.ChainMail

/-- Two lifts to the line that agree at one point of a connected space are equal. -/
theorem lift_unique {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] {f g : A → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ a, Circle.exp (f a) = Circle.exp (g a)) {a₀ : A}
    (h₀ : f a₀ = g a₀) : f = g :=
  Circle.isCoveringMap_exp.eq_of_comp_eq hf hg (funext h) a₀ h₀

/-- A lift of an injective map of the circle to itself has period other than zero and is
injective. -/
theorem lift_injective {h : ℝ → ℝ} (hc : Continuous h) {c : ℝ}
    (hper : ∀ x, h (x + 2 * π) = h x + c)
    (hi : ∀ x x', Circle.exp (h x) = Circle.exp (h x') → Circle.exp x = Circle.exp x') :
    c ≠ 0 ∧ Injective h := by
  have hc0 : c ≠ 0 := fun hc0 => by
    obtain ⟨x, hx⟩ : (0 : ℝ) ∈ range fun x => h x - h (x + π) := by
      have hπ : (fun x => h x - h (x + π)) π = -(h 0 - h (0 + π)) := by
        show h π - h (π + π) = _
        rw [show π + π = 0 + 2 * π by ring, hper, hc0]
        simp
      have hk : Continuous fun x => h x - h (x + π) := hc.sub (hc.comp (continuous_add_const π))
      rcases le_total (h 0 - h (0 + π)) 0 with hle | hle
      · exact intermediate_value_univ 0 π hk ⟨hle, by simp only [hπ]; linarith⟩
      · exact intermediate_value_univ π 0 hk ⟨by simp only [hπ]; linarith, hle⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hi x (x + π) (by rw [sub_eq_zero.1 hx]))
    have : (2 * m + 1 : ℤ) = 0 := by
      have h0 : ((2 * m + 1 : ℤ) : ℝ) * π = 0 := by push_cast; linarith
      exact_mod_cast (mul_eq_zero.1 h0).resolve_right Real.pi_ne_zero
    omega
  refine ⟨hc0, fun x x' e => ?_⟩
  obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 (hi x x' (by rw [e]))
  have hadd : ∀ n : ℤ, h (x' + n * (2 * π)) = h x' + n * c := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show x' + ((n : ℤ) + 1 : ℤ) * (2 * π) = x' + ((n : ℤ) : ℝ) * (2 * π) + 2 * π by
        push_cast; ring, hper, ih]
      push_cast; ring
    | pred n ih =>
      have := hper (x' + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * π))
      rw [show x' + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * π) + 2 * π
        = x' + ((-(n : ℤ) : ℤ) : ℝ) * (2 * π) by push_cast; ring, ih] at this
      push_cast at this ⊢
      linarith
  have hm : (m : ℝ) * c = 0 := by linarith [hadd m]
  rw [(mul_eq_zero.1 hm).resolve_right hc0]
  simp

/-- A lift of an injective map of the circle to itself that increases somewhere increases, by
one turn on each turn. -/
theorem lift_strictMono {h : ℝ → ℝ} (hc : Continuous h) {c : ℝ} (hc1 : Circle.exp c = 1)
    (hper : ∀ x, h (x + 2 * π) = h x + c)
    (hi : ∀ x x', Circle.exp (h x) = Circle.exp (h x') → Circle.exp x = Circle.exp x')
    (hpos : 0 < c ∨ ∃ x x', x < x' ∧ h x < h x') :
    StrictMono h ∧ c = 2 * π := by
  obtain ⟨-, hinj⟩ := lift_injective hc hper hi
  have h2π : 0 < 2 * π := by positivity
  have hmono : StrictMono h := by
    refine (hc.strictMono_of_inj hinj).resolve_right fun hanti => ?_
    rcases hpos with hpos | ⟨x, x', hlt, hh⟩
    · linarith [hanti (show (0 : ℝ) < 0 + 2 * π by linarith), hper 0]
    · exact lt_asymm hh (hanti hlt)
  refine ⟨hmono, ?_⟩
  have hcpos : 0 < c := by linarith [hmono (show (0 : ℝ) < 0 + 2 * π by linarith), hper 0]
  obtain ⟨m, rfl⟩ := Circle.exp_eq_one.1 hc1
  have hm : (0 : ℝ) < m := pos_of_mul_pos_left hcpos h2π.le
  by_contra hne
  have hm2 : (2 : ℝ) ≤ m := by
    have h1 : 0 < m := by exact_mod_cast hm
    have h2 : m ≠ 1 := fun h => hne (by simp [h])
    exact_mod_cast (show (2 : ℤ) ≤ m by omega)
  obtain ⟨x, hx, hxe⟩ := intermediate_value_Ioo h2π.le hc.continuousOn
    (show h 0 + 2 * π ∈ Ioo (h 0) (h (2 * π)) by
      have := hper 0
      rw [zero_add] at this
      exact ⟨by linarith, by nlinarith⟩)
  obtain ⟨k, rfl⟩ := Circle.exp_eq_exp.1 (hi x 0 (by rw [hxe, Circle.exp_add_two_pi]))
  have hk0 : (0 : ℝ) < k := pos_of_mul_pos_left (by linarith [hx.1]) h2π.le
  have hk1 : (k : ℝ) < 1 := by nlinarith [hx.2]
  norm_cast at hk0 hk1
  omega

/-- A map of a band that lifts to the line on one circle lifts on the whole band. -/
theorem exists_periodicLift {B : ℝ × Circle → Circle} (hB : Continuous B) {s : ℝ}
    {g : Circle → ℝ} (hg : Continuous g) (h : ∀ φ, B (s, φ) = Circle.exp (g φ)) :
    ∃ G : ℝ × Circle → ℝ, Continuous G ∧ (∀ φ, G (s, φ) = g φ) ∧ ∀ p, Circle.exp (G p) = B p := by
  let f : C(ℝ × ℝ, Circle) := ⟨fun p => B (p.1, Circle.exp p.2), by fun_prop⟩
  obtain ⟨G, ⟨hG0, hG⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f (s, 0)
    (g (Circle.exp 0)) (h _).symm
  have hexp : ∀ x y, Circle.exp (G (x, y)) = B (x, Circle.exp y) := fun x y => congrFun hG (x, y)
  have hcol : ∀ y, G (s, y) = g (Circle.exp y) := fun y => congrFun (lift_unique
    (f := fun y => G (s, y)) (g := fun y => g (Circle.exp y)) (by fun_prop)
    (hg.comp Circle.exp.continuous) (fun y => by rw [hexp, h]) (a₀ := 0) hG0) y
  have hy : ∀ x, Periodic (fun y => G (x, y)) (2 * π) := fun x y =>
    congrFun (lift_unique (f := fun p : ℝ × ℝ => G (p.1, p.2 + 2 * π)) (by fun_prop)
      G.continuous
      (fun p => by rw [hexp, Circle.exp_add_two_pi, ← hexp])
      (a₀ := (s, 0)) (by rw [hcol, hcol, Circle.exp_add_two_pi])) (x, y)
  have hkey : ∀ x y, G (x, Complex.arg (Circle.exp y : ℂ)) = G (x, y) := fun x y => by
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp y))
    rw [hn]
    exact (hy x).int_mul n y
  refine ⟨fun p => G (p.1, Complex.arg (p.2 : ℂ)), ?_, fun φ => ?_, fun p => ?_⟩
  · have hq : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) Circle.exp) := IsOpenQuotientMap.id.prodMap
      ⟨Circle.exp_surjective, Circle.exp.continuous, isLocalHomeomorph_circleExp.isOpenMap⟩
    refine hq.continuous_comp_iff.1 (G.continuous.congr fun p => ?_)
    exact (hkey p.1 p.2).symm
  · obtain ⟨y, rfl⟩ := Circle.exp_surjective φ
    exact (hkey s y).trans (hcol y)
  · rw [hexp, Circle.exp_arg]

/-- **The angle shift.** A map of the torus that is injective on longitudes, has degree zero on
one meridian and increases somewhere along one longitude, adds to the longitude a continuous
angle which keeps each of its lifts increasing. -/
theorem exists_angleShift {b : Circle × Circle → Circle} (hb : Continuous b)
    (hi : ∀ φ, Injective fun a => b (a, φ))
    (hloop : ∃ (a₀ : Circle) (g : Circle → ℝ), Continuous g ∧
      ∀ φ, b (a₀, φ) = Circle.exp (g φ))
    (hup : ∃ (φ : Circle) (g : ℝ → ℝ) (t₀ t₁ : ℝ), t₀ < t₁ ∧ ContinuousOn g (Icc t₀ t₁) ∧
      (∀ t ∈ Icc t₀ t₁, b (Circle.exp t, φ) = Circle.exp (g t)) ∧ g t₀ < g t₁) :
    ∃ D : Circle × Circle → ℝ, Continuous D ∧ (∀ a φ, b (a, φ) = a * Circle.exp (D (a, φ))) ∧
      ∀ φ, StrictMono fun t => t + D (Circle.exp t, φ) := by
  obtain ⟨a₀, g, hg, hloop⟩ := hloop
  obtain ⟨s, rfl⟩ := Circle.exp_surjective a₀
  obtain ⟨G, hGc, hcol, hexp⟩ :=
    exists_periodicLift (B := fun p => b (Circle.exp p.1, p.2)) (by fun_prop) hg hloop
  have : PreconnectedSpace Circle :=
    (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace
  set c := G (s + 2 * π, 1) - G (s, 1) with hcdef
  have hc1 : Circle.exp c = 1 := by
    rw [hcdef, Circle.exp_sub, hexp, hexp]
    simp
  have hx : ∀ x φ, G (x + 2 * π, φ) = G (x, φ) + c := fun x φ =>
    congrFun (lift_unique (f := fun p : ℝ × Circle => G (p.1 + 2 * π, p.2)) (by fun_prop)
      (g := fun p => G p + c) (by fun_prop)
      (fun p => by simp [Circle.exp_add, hc1, hexp])
      (a₀ := (s, 1)) (by simp [hcdef])) (x, φ)
  have hinj : ∀ φ x x', Circle.exp (G (x, φ)) = Circle.exp (G (x', φ)) →
      Circle.exp x = Circle.exp x' := fun φ x x' e => hi φ (by simpa only [hexp] using e)
  have hkey : ∀ φ, StrictMono (fun x => G (x, φ)) ∧ c = 2 * π := by
    refine fun φ => lift_strictMono (by fun_prop) hc1 (fun x => hx x φ) (hinj φ) (.inl ?_)
    obtain ⟨φ₀, k, t₀, t₁, ht, hk, hke, hlt⟩ := hup
    have : PreconnectedSpace (Icc t₀ t₁) := Subtype.preconnectedSpace isPreconnected_Icc
    have heq := lift_unique (A := Icc t₀ t₁)
      (f := fun t => G (t.1, φ₀) - G (t₀, φ₀) + k t₀)
      (g := fun t => k t.1) (by fun_prop) (hk.comp_continuous continuous_subtype_val fun t => t.2)
      (fun t => by
        rw [Circle.exp_add, Circle.exp_sub, hexp, hexp, ← hke t₀ (left_mem_Icc.2 ht.le),
          ← hke t.1 t.2]
        simp)
      (a₀ := ⟨t₀, left_mem_Icc.2 ht.le⟩) (by simp)
    have h1 := congrFun heq ⟨t₁, right_mem_Icc.2 ht.le⟩
    simp only at h1
    rw [(lift_strictMono (by fun_prop) hc1 (fun x => hx x φ₀) (hinj φ₀)
      (.inr ⟨t₀, t₁, ht, by linarith⟩)).2]
    positivity
  have hper : ∀ φ, Periodic (fun x => G (x, φ) - x) (2 * π) := fun φ x => by
    simp only [hx, (hkey φ).2]; ring
  let D : Circle × Circle → ℝ := fun p =>
    G (Complex.arg (p.1 : ℂ), p.2) - Complex.arg (p.1 : ℂ)
  have hD : ∀ x φ, D (Circle.exp x, φ) = G (x, φ) - x := fun x φ => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp x))
    show G (_, _) - _ = _
    rw [hm]
    exact (hper φ).int_mul m x
  have hq : IsOpenQuotientMap (Prod.map Circle.exp (id : Circle → Circle)) :=
    IsOpenQuotientMap.prodMap
      ⟨Circle.exp_surjective, Circle.exp.continuous, isLocalHomeomorph_circleExp.isOpenMap⟩
      IsOpenQuotientMap.id
  refine ⟨D, hq.continuous_comp_iff.1 ?_, fun a φ => ?_, fun φ => ?_⟩
  · rw [show D ∘ Prod.map Circle.exp id = fun p : ℝ × Circle => G p - p.1 from
      funext fun p => hD p.1 p.2]
    fun_prop
  · obtain ⟨x, rfl⟩ := Circle.exp_surjective a
    rw [hD, ← Circle.exp_add, show x + (G (x, φ) - x) = G (x, φ) by ring, hexp]
  · simpa only [hD, add_sub_cancel] using (hkey φ).1

/-- The taper from no shift near the core to the whole shift on the boundary. -/
private def taper (r : ℝ) : ℝ := max 0 (min 1 (2 * r - 1))

/-- **The extension over the solid torus.** A shift of the longitude that keeps lifts increasing,
with a turn of the meridian by a constant, extends to a bijection that turns the disc and is
linear near the core. -/
theorem exists_coreExtension {D : Circle × Circle → ℝ} (hD : Continuous D)
    (hmono : ∀ φ, StrictMono fun t => t + D (Circle.exp t, φ)) (u : Circle) :
    ∃ H : Circle × ℂ → Circle × ℂ, Continuous H ∧ Bijective H ∧
      (∀ p, (H p).2 = u * p.2) ∧
      (∀ a φ : Circle, H (a, (φ : ℂ)) = (a * Circle.exp (D (a, φ)), (u : ℂ) * φ)) ∧
      ∀ a z, ‖z‖ ≤ 1 / 2 → H (a, z) = (a, u * z) := by
  let s : Circle × ℂ → ℝ := fun p => taper ‖p.2‖ * D (p.1, direction p.2)
  let H : Circle × ℂ → Circle × ℂ := fun p => (p.1 * Circle.exp (s p), u * p.2)
  have hnear : ∀ p : Circle × ℂ, ‖p.2‖ ≤ 1 / 2 → s p = 0 := fun p hp => by
    show max 0 (min 1 (2 * ‖p.2‖ - 1)) * _ = 0
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)), zero_mul]
  have hs : Continuous s := continuous_iff_continuousAt.2 fun p => by
    by_cases h0 : p.2 = 0
    · have hopen : IsOpen {q : Circle × ℂ | ‖q.2‖ < 1 / 2} :=
        isOpen_lt (by fun_prop) continuous_const
      exact (continuousAt_const (y := (0 : ℝ))).congr (Filter.eventuallyEq_of_mem
        (hopen.mem_nhds (by simp [h0])) fun q hq => (hnear q (le_of_lt hq)).symm)
    · have hdir : ContinuousAt (fun q : Circle × ℂ => direction q.2) p :=
        ((Canon.CraneYetter.continuousOn_direction.continuousAt
          (isOpen_ne.mem_nhds h0)).comp (f := Prod.snd) continuousAt_snd)
      have ht : Continuous fun q : Circle × ℂ => taper ‖q.2‖ := by unfold taper; fun_prop
      exact ht.continuousAt.mul (hD.continuousAt.comp (continuousAt_fst.prodMk hdir))
  have hline : ∀ z, StrictMono fun t => t + s (Circle.exp t, z) := fun z t t' htt => by
    have h0 : 0 ≤ taper ‖z‖ := le_max_left _ _
    have h1 : taper ‖z‖ ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have := hmono (direction z) htt
    simp only [s] at this ⊢
    rcases h0.eq_or_lt with h | h
    · simpa [← h] using htt
    · nlinarith [mul_lt_mul_of_pos_left this h]
  have hexp : ∀ t z, H (Circle.exp t, z) = (Circle.exp (t + s (Circle.exp t, z)), u * z) :=
    fun t z => by simp [H, Circle.exp_add]
  have hu : (u : ℂ) ≠ 0 := Circle.coe_ne_zero u
  refine ⟨H, by fun_prop, ⟨?_, ?_⟩, fun _ => rfl, fun a φ => ?_, fun a z hz => ?_⟩
  · rintro ⟨a, z⟩ ⟨a', z'⟩ e
    obtain rfl : z = z' := mul_left_cancel₀ hu (congrArg Prod.snd e)
    obtain ⟨t, rfl⟩ := Circle.exp_surjective a
    obtain ⟨t', rfl⟩ := Circle.exp_surjective a'
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((congrArg Prod.fst ((hexp t z).symm.trans
      (e.trans (hexp t' z)))) :)
    have hm' : Circle.exp (t' + m * (2 * π)) = Circle.exp t' :=
      Circle.exp_eq_exp.2 ⟨m, rfl⟩
    have : t = t' + m * (2 * π) := (hline z).injective (by
      simp only [hm']; linarith)
    rw [this, hm']
  · rintro ⟨a, w⟩
    obtain ⟨x, rfl⟩ := Circle.exp_surjective a
    set z := (u : ℂ)⁻¹ * w
    set f : ℝ → ℝ := fun t => t + s (Circle.exp t, z)
    have h2π : 0 < 2 * π := by positivity
    obtain ⟨t, -, ht⟩ : toIcoMod h2π (f 0) x ∈ f '' Icc 0 (2 * π) := by
      refine intermediate_value_Icc h2π.le (by fun_prop) ?_
      have hm := toIcoMod_mem_Ico h2π (f 0) x
      have : f (2 * π) = f 0 + 2 * π := by simp [f, add_comm]
      exact ⟨hm.1, this ▸ hm.2.le⟩
    refine ⟨(Circle.exp t, z), ?_⟩
    rw [hexp]
    refine Prod.ext ?_ (by simp [z, hu])
    show Circle.exp (f t) = Circle.exp x
    exact Circle.exp_eq_exp.2 ⟨-toIcoDiv h2π (f 0) x, by
      rw [ht, toIcoMod, zsmul_eq_mul]; push_cast; ring⟩
  · have hd : direction (φ : ℂ) = φ := by
      simpa using Canon.CraneYetter.direction_mul one_pos φ
    have ht : taper 1 = 1 := by norm_num [taper]
    simp [H, s, hd, ht, Circle.norm_coe]
  · simp [H, hnear (a, z) hz]

end HandleCalculus.ChainMail

end
