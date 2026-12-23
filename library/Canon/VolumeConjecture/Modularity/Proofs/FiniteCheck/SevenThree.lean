/-
The residues of the sums of the knot 7₃ of bounded level.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Data
import Canon.VolumeConjecture.Modularity.Proofs.FiniteCheck.Residues

/-!
# The sum of `7₃` modulo a prime

With `P i = (w)_i`, `R i = (w⁻¹)_{N-1-i}` and `T m = m (m - 1) / 2` the scaled sum is
`∑ P b ^ 2 w ^ (-2 b - T b) A b C b`: here `A` is the convolution of `(-1) ^ a R a w ^ (-a)` with
`w ^ T m`, `C` that of `(-1) ^ c R c w ^ (c² + 2 c - T c)` with `D j w ^ (-T j)`, and `D` that of
`R d w ^ (T (d + 1) + d)` with `w ^ (-T m)`.

## Main results

* `VolumeConjecture.ModularityAux.SevenThree.cast_value`: the residue is that of the scaled sum.
* `VolumeConjecture.ModularityAux.SevenThree.sumAt_ne_zero`: the sums of bounded level do not
  vanish.
-/

open Finset VolumeConjecture.Expansion

open Canon (qPochhammer)

namespace VolumeConjecture.ModularityAux.SevenThree

open TwistCheck

open Expansion.SevenThree (sumData mem_indices)

/-- The residue of the scaled sum. -/
noncomputable def value (N p w : ℕ) : ℕ :=
  withLit N fun N => withLit p fun p => withLit w fun w => withLit (powRes N p w 0 1) fun v =>
  withLit (Nat.sub p 1) fun m => withLit (symbolDown N p v) fun R =>
  withLit (chirp N p 1 v) fun T =>
  withLit (lowPlaces N p (Nat.mul (mulTable p N R (chirp N p (Nat.mul m v) 1)) (chirp N p 1 w)))
    fun A =>
  withLit (lowPlaces N p (Nat.mul (mulTable p N R (chirp N p (Nat.mul w w) w)) T)) fun D =>
  withLit (lowPlaces N p (Nat.mul
    (mulTable p N R (chirp N p (Nat.mul m (Nat.mul (Nat.mul w w) w)) w)) (mulTable p N D T)))
    fun C =>
  withLit (symbolUp N p w) fun P =>
    dotTables N p (mulTable p N (mulTable p N P P) (chirp N p (Nat.mul v v) v)) (mulTable p N A C)

/-- The exponents of a term. -/
theorem exponents (a b c d : ℕ) :
    powerExponent sumData ![(a : ℤ), b, c, d] =
        tri a - a * b - b * b - b + 2 * b * c + b * d - tri c + c - c * d + d ∧
      signExponent sumData ![(a : ℤ), b, c, d] = a + c + 2 * ((b : ℤ) - 2 * c - d) := by
  constructor
  · rw [powerExponent]
    have h : ∑ i, ∑ j, sumData.quad i j * ![(a : ℤ), b, c, d] i * ![(a : ℤ), b, c, d] j +
        ∑ i, sumData.lin i * ![(a : ℤ), b, c, d] i =
          ((tri a - a * b - b * b - b + 2 * b * c + b * d - tri c + c - c * d + d : ℤ) : ℚ) := by
      simp [sumData, Fin.sum_univ_four, cast_tri]
      ring
    rw [h, Int.floor_intCast]
  · rw [signExponent]
    have h : 2 * ∑ i, sumData.linN i * ![(a : ℤ), b, c, d] i =
        ((a + c + 2 * ((b : ℤ) - 2 * c - d) : ℤ) : ℚ) := by
      simp [sumData, Fin.sum_univ_four]
      ring
    rw [h, Int.floor_intCast]

/-- The sum over the range is an iterated sum. -/
theorem sum_indices {M : Type*} [AddCommMonoid M] (N : ℕ) (f : (Fin 4 → ℤ) → M) :
    ∑ k ∈ sumData.indices N, f k =
      ∑ b ∈ range N, ∑ a ∈ range (b + 1), ∑ c ∈ range (b + 1), ∑ d ∈ range (b - c + 1),
        f ![(a : ℤ), b, c, d] := by
  simp only [sum_sigma']
  symm
  refine sum_nbij' (fun i => ![(i.2.1 : ℤ), i.1, i.2.2.1, i.2.2.2])
    (fun k => ⟨(k 1).toNat, (k 0).toNat, (k 2).toNat, (k 3).toNat⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨b, a, c, d⟩ h
    simp [mem_indices] at h ⊢
    omega
  · intro k h
    simp [mem_indices] at h ⊢
    omega
  · rintro ⟨b, a, c, d⟩ -
    simp
  · intro k h
    simp [mem_indices] at h
    funext i
    fin_cases i <;> simp <;> omega
  · intros
    rfl

/-- **The residue of the scaled sum.** -/
theorem cast_value {N p w : ℕ} [Fact p.Prime] (h : IsValidRoot N p w) :
    (value N p w : ZMod p) = scaledSum sumData N (w : ZMod p) := by
  have hq := h.isPrimitiveRoot
  have hq0 : (w : ZMod p) ≠ 0 := hq.ne_zero h.1.ne'
  rw [scaledSum_eq_sum_zpow sumData hq h.1, sum_indices, value]
  simp only [withLit_eq]
  have hR := isTable_symbolDown (N := N) (p := p) (powRes N p w 0 1)
  have hT := isTable_chirp (N := N) (p := p) 1 (powRes N p w 0 1)
  have hA := (hR.mul h (isTable_chirp (Nat.mul (Nat.sub p 1) (powRes N p w 0 1)) 1)).convolve h
    (isTable_chirp 1 w)
  have hD := (hR.mul h (isTable_chirp (Nat.mul w w) w)).convolve h hT
  have hC := (hR.mul h (isTable_chirp (Nat.mul (Nat.sub p 1) (Nat.mul (Nat.mul w w) w)) w)).convolve
    h (hD.mul h hT)
  rw [(((isTable_symbolUp w).mul h (isTable_symbolUp w)).mul h (isTable_chirp _ _)).cast_dot h
    (hA.mul h hC)]
  simp only [cast_powRes_inv h, Nat.mul_eq, Nat.cast_mul, cast_pred, Nat.cast_one, mul_pow]
  refine sum_congr rfl fun b hb => ?_
  rw [mem_range] at hb
  rw [sum_mul_sum, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [mem_range] at ha hc
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun d hd => ?_
  rw [mem_range] at hd
  obtain ⟨hpow, hsign⟩ := exponents a b c d
  rw [hpow, hsign]
  have he : (tri a : ℤ) - a * b - b * b - b + 2 * b * c + b * d - tri c + c - c * d + d =
      -((b + b + tri b + a + tri (b - c) + tri (b - c - d) : ℕ) : ℤ) +
        ((c + c + c + tri c + (d + d + tri d) + tri (b - a) : ℕ) : ℤ) := by
    have h1 := two_mul_tri b
    have h2 := two_mul_tri a
    have h3 := two_mul_tri (b - a)
    have h4 := two_mul_tri c
    have h5 := two_mul_tri (b - c)
    have h6 := two_mul_tri (b - c - d)
    have h7 := two_mul_tri d
    push_cast [Nat.cast_sub (show a ≤ b by omega), Nat.cast_sub (show c ≤ b by omega),
      Nat.cast_sub (show d ≤ b - c by omega)] at h3 h5 h6 ⊢
    linarith
  have hs : (-1 : ZMod p) ^ ((a : ℤ) + c + 2 * ((b : ℤ) - 2 * c - d)) =
      (-1) ^ a * (-1) ^ c := by
    rw [zpow_add₀ (by simp), zpow_add₀ (by simp), zpow_mul]
    simp
  rw [hs, he, zpow_add₀ hq0]
  simp only [zpow_neg, zpow_natCast, inv_pow, pow_add]
  show _ = (∏ j : Fin 6, _) * _
  simp [Fin.prod_univ_six, sumData, DilogTerm.index, Fin.sum_univ_four, scaledSymbol,
    pow_pred_eq_inv hq h.1]
  ring

/-- Primes `p` and roots of order `N` modulo `p` at which the sum is not zero, `1 ≤ N ≤ 160`. -/
def firstCertificates : List (ℕ × ℕ × ℕ) :=
  [
    (1, 2, 1), (2, 3, 2), (3, 7, 4), (4, 13, 8), (5, 11, 4), (6, 7, 3), (7, 29, 16), (8, 17, 9),
    (9, 19, 4), (10, 11, 2), (11, 23, 4), (12, 13, 2), (13, 53, 16), (14, 29, 4), (15, 31, 9),
    (16, 17, 3), (17, 103, 64), (18, 19, 2), (19, 191, 69), (20, 41, 36), (21, 43, 9),
    (22, 23, 5), (23, 47, 4), (24, 73, 52), (25, 101, 16), (26, 53, 4), (27, 109, 81),
    (28, 29, 2), (29, 59, 4), (30, 31, 3), (31, 311, 91), (32, 97, 28), (33, 67, 4),
    (34, 103, 27), (35, 71, 4), (36, 37, 2), (37, 149, 16), (38, 191, 38), (39, 79, 4),
    (40, 41, 6), (41, 83, 4), (42, 43, 3), (43, 173, 16), (44, 89, 9), (45, 181, 16),
    (46, 47, 5), (47, 283, 64), (48, 97, 25), (49, 197, 16), (50, 101, 4), (51, 103, 4),
    (52, 53, 2), (53, 107, 4), (54, 109, 36), (55, 331, 67), (56, 113, 9), (57, 229, 81),
    (58, 59, 2), (59, 709, 551), (60, 61, 2), (61, 367, 64), (62, 311, 264), (63, 127, 9),
    (64, 193, 125), (65, 131, 4), (66, 67, 2), (67, 269, 16), (68, 137, 9), (69, 139, 4),
    (70, 71, 7), (71, 569, 256), (72, 73, 5), (73, 293, 16), (74, 149, 4), (75, 151, 25),
    (76, 229, 8), (77, 463, 64), (78, 79, 3), (79, 317, 16), (80, 241, 102), (81, 163, 4),
    (82, 83, 2), (83, 167, 4), (84, 337, 227), (85, 1021, 12), (86, 173, 4), (87, 349, 16),
    (88, 89, 3), (89, 179, 4), (90, 181, 4), (91, 911, 113), (92, 277, 8), (93, 373, 16),
    (94, 283, 8), (95, 191, 4), (96, 97, 5), (97, 389, 16), (98, 197, 4), (99, 199, 4),
    (100, 101, 2), (101, 607, 64), (102, 103, 5), (103, 619, 64), (104, 313, 30), (105, 211, 4),
    (106, 107, 2), (107, 643, 64), (108, 109, 6), (109, 1091, 1024), (110, 331, 27),
    (111, 223, 9), (112, 113, 3), (113, 227, 4), (114, 229, 36), (115, 461, 16), (116, 233, 9),
    (117, 937, 256), (118, 709, 64), (119, 239, 4), (120, 241, 49), (121, 727, 64),
    (122, 367, 27), (123, 739, 729), (124, 373, 8), (125, 251, 9), (126, 127, 3), (127, 509, 16),
    (128, 257, 9), (129, 1033, 256), (130, 131, 2), (131, 263, 4), (132, 397, 125),
    (133, 1597, 902), (134, 269, 4), (135, 271, 4), (136, 137, 3), (137, 823, 64), (138, 139, 2),
    (139, 557, 16), (140, 281, 9), (141, 283, 9), (142, 569, 81), (143, 859, 64),
    (144, 433, 125), (145, 1451, 1024), (146, 293, 4), (147, 883, 64), (148, 149, 2),
    (149, 1193, 256), (150, 601, 598), (151, 907, 64), (152, 457, 125), (153, 307, 25),
    (154, 463, 27), (155, 311, 4), (156, 157, 5), (157, 1571, 1024), (158, 317, 4),
    (159, 3181, 2025), (160, 641, 81)]

/-- Primes `p` and roots of order `N` modulo `p` at which the sum is not zero, `161 ≤ N ≤ 256`. -/
def secondCertificates : List (ℕ × ℕ × ℕ) :=
  [
    (161, 967, 64), (162, 163, 2), (163, 653, 16), (164, 821, 32), (165, 331, 9), (166, 167, 5),
    (167, 2339, 11), (168, 337, 100), (169, 677, 16), (170, 1021, 64), (171, 2053, 2043),
    (172, 173, 2), (173, 347, 4), (174, 349, 4), (175, 701, 16), (176, 353, 9), (177, 709, 16),
    (178, 179, 2), (179, 359, 4), (180, 181, 2), (181, 1087, 64), (182, 547, 8), (183, 367, 4),
    (184, 1289, 898), (185, 1481, 256), (186, 373, 4), (187, 1123, 64), (188, 941, 32),
    (189, 379, 4), (190, 191, 19), (191, 383, 4), (192, 193, 5), (193, 773, 16), (194, 389, 4),
    (195, 1171, 64), (196, 197, 2), (197, 3547, 3213), (198, 199, 3), (199, 797, 16),
    (200, 401, 9), (201, 1609, 256), (202, 607, 27), (203, 2437, 1659), (204, 409, 32),
    (205, 821, 16), (206, 619, 8), (207, 829, 16), (208, 1249, 243), (209, 419, 4),
    (210, 211, 2), (211, 2111, 1024), (212, 1061, 32), (213, 853, 16), (214, 643, 8),
    (215, 431, 25), (216, 433, 25), (217, 1303, 64), (218, 1091, 32), (219, 439, 25),
    (220, 661, 8), (221, 443, 4), (222, 223, 3), (223, 2677, 1419), (224, 449, 9),
    (225, 1801, 1158), (226, 227, 2), (227, 5449, 5194), (228, 229, 6), (229, 2749, 1347),
    (230, 461, 4), (231, 463, 4), (232, 233, 3), (233, 467, 4), (234, 937, 625), (235, 941, 16),
    (236, 709, 8), (237, 1423, 729), (238, 239, 7), (239, 479, 4), (240, 241, 7),
    (241, 1447, 64), (242, 727, 27), (243, 487, 4), (244, 733, 8), (245, 491, 4), (246, 739, 27),
    (247, 1483, 64), (248, 1489, 18), (249, 499, 25), (250, 251, 6), (251, 503, 4),
    (252, 757, 8), (253, 1013, 81), (254, 509, 4), (255, 1021, 625), (256, 257, 3)]

/-- Primes `p` and roots of order `N` modulo `p` at which the sum is not zero, `257 ≤ N ≤ 336`. -/
def thirdCertificates : List (ℕ × ℕ × ℕ) :=
  [
    (257, 1543, 64), (258, 1033, 625), (259, 2591, 1024), (260, 521, 9), (261, 523, 4),
    (262, 263, 5), (263, 1579, 64), (264, 1321, 955), (265, 1061, 16), (266, 1597, 64),
    (267, 1069, 81), (268, 269, 2), (269, 2153, 256), (270, 271, 6), (271, 1627, 64),
    (272, 1361, 243), (273, 547, 4), (274, 823, 27), (275, 3301, 3281), (276, 277, 5),
    (277, 1109, 16), (278, 557, 4), (279, 1117, 16), (280, 281, 3), (281, 563, 4), (282, 283, 3),
    (283, 1699, 64), (284, 569, 9), (285, 571, 9), (286, 859, 8), (287, 1723, 64),
    (288, 577, 25), (289, 3469, 627), (290, 1451, 32), (291, 1747, 64), (292, 293, 2),
    (293, 587, 4), (294, 883, 8), (295, 1181, 625), (296, 593, 9), (297, 1783, 64),
    (298, 1193, 81), (299, 599, 4), (300, 601, 49), (301, 3011, 1024), (302, 907, 8),
    (303, 607, 4), (304, 1217, 81), (305, 1831, 64), (306, 307, 5), (307, 1229, 16),
    (308, 617, 9), (309, 619, 4), (310, 311, 17), (311, 1867, 64), (312, 313, 10),
    (313, 1879, 64), (314, 1571, 32), (315, 631, 9), (316, 317, 2), (317, 8243, 2601),
    (318, 3181, 2449), (319, 1277, 16), (320, 641, 9), (321, 643, 49), (322, 967, 27),
    (323, 647, 4), (324, 1297, 921), (325, 1301, 16), (326, 653, 4), (327, 2617, 256),
    (328, 2297, 2187), (329, 659, 4), (330, 331, 3), (331, 1987, 64), (332, 997, 8),
    (333, 1999, 729), (334, 2339, 128), (335, 2011, 729), (336, 337, 10)]

/-- Primes `p` and roots of order `N` modulo `p` at which the sum is not zero, `337 ≤ N ≤ 352`. -/
def fourthCertificates : List (ℕ × ℕ × ℕ) :=
  [
    (337, 3371, 1024), (338, 677, 4), (339, 2713, 256), (340, 1021, 8), (341, 683, 25),
    (342, 2053, 64), (343, 1373, 16), (344, 1033, 125), (345, 691, 9), (346, 347, 2),
    (347, 2083, 64), (348, 349, 2), (349, 3491, 1024), (350, 701, 4), (351, 3511, 1024),
    (352, 353, 3)]

theorem firstCertificates_check : ∀ c ∈ firstCertificates,
    IsValidRoot c.1 c.2.1 c.2.2 ∧ value c.1 c.2.1 c.2.2 % c.2.1 ≠ 0 := by
  iterate 7 refine forall_mem_of_take_drop 20 (by decide +kernel) ?_
  decide +kernel

theorem firstCertificates_fst : firstCertificates.map Prod.fst = List.range' 1 160 := by
  decide +kernel

theorem secondCertificates_check : ∀ c ∈ secondCertificates,
    IsValidRoot c.1 c.2.1 c.2.2 ∧ value c.1 c.2.1 c.2.2 % c.2.1 ≠ 0 := by
  iterate 7 refine forall_mem_of_take_drop 12 (by decide +kernel) ?_
  decide +kernel

theorem secondCertificates_fst : secondCertificates.map Prod.fst = List.range' 161 96 := by
  decide +kernel

theorem thirdCertificates_check : ∀ c ∈ thirdCertificates,
    IsValidRoot c.1 c.2.1 c.2.2 ∧ value c.1 c.2.1 c.2.2 % c.2.1 ≠ 0 := by
  iterate 7 refine forall_mem_of_take_drop 10 (by decide +kernel) ?_
  decide +kernel

theorem thirdCertificates_fst : thirdCertificates.map Prod.fst = List.range' 257 80 := by
  decide +kernel

theorem fourthCertificates_check : ∀ c ∈ fourthCertificates,
    IsValidRoot c.1 c.2.1 c.2.2 ∧ value c.1 c.2.1 c.2.2 % c.2.1 ≠ 0 := by
  refine forall_mem_of_take_drop 8 (by decide +kernel) ?_
  decide +kernel

theorem fourthCertificates_fst : fourthCertificates.map Prod.fst = List.range' 337 16 := by
  decide +kernel

/-- **The sums of `7₃` of level at most `352` do not vanish.** -/
theorem sumAt_ne_zero {N : ℕ} (hN : 0 < N) (hN' : N ≤ 352) {z : ℂ} (hz : IsPrimitiveRoot z N) :
    sumAt sumData N z ≠ 0 := by
  obtain h | h | h | h : N ≤ 160 ∨ (161 ≤ N ∧ N ≤ 256) ∨ (257 ≤ N ∧ N ≤ 336) ∨ 337 ≤ N := by omega
  · exact sumAt_ne_zero_of_certificates sumData value cast_value firstCertificates_fst
      firstCertificates_check hN (by omega) hz
  · exact sumAt_ne_zero_of_certificates sumData value cast_value secondCertificates_fst
      secondCertificates_check h.1 (by omega) hz
  · exact sumAt_ne_zero_of_certificates sumData value cast_value thirdCertificates_fst
      thirdCertificates_check h.1 (by omega) hz
  · exact sumAt_ne_zero_of_certificates sumData value cast_value fourthCertificates_fst
      fourthCertificates_check h (by omega) hz

end VolumeConjecture.ModularityAux.SevenThree
