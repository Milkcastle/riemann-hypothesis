# 증명의 큰 줄기: 최종 정리에서 거꾸로 읽기

이 문서는 `src/`의 Lean 증명을 최종 정리 `riemannHypothesis`에서 출발해 거꾸로 따라가며, 어떤 정리가 어떤 정리에 기대는지를 사람이 읽을 수 있는 순서로 정리한 것이다. 인터랙티브 그래프는 [`docs/depgraph/index.html`](depgraph/index.html)에 있고, 만드는 방법은 [`docs/depgraph/README.md`](depgraph/README.md)에 있다.

> **읽기 전에.** 아래 내용은 소스의 docstring과 파일 머리말, `GUIDE.md`, `INDEX.md`를 근거로 요약한 것이다. 각 단계마다 근거가 된 Lean 이름과 파일을 적었다. 수학적 내용을 독립적으로 검증한 것은 아니다. "해설"이라고 표시한 문단은 요약자의 해석이며 원문 근거가 따로 없다.

## 0. 한눈에 보기

```mermaid
flowchart TD
  RH["riemannHypothesis<br/>(Main.lean)"] --> ZL["zeta_zeros_on_line<br/>반평면 → 임계선"]
  RH --> GRH["grh<br/>Re s > 1/2에서 L(s, χ) ≠ 0"]
  ZL --> ZoL["zeros_on_line<br/>함수방정식 + 켤레"]
  GRH --> CRIT["LFunction_ne_zero_of_primeRemainder_le<br/>한쪽 판정법"]
  GRH --> OSB["eventually_primeRemainder_le_mul_rpow<br/>R(y) ≤ C·y^(−1/2+ε)"]
  OSB --> NAT["eventually_primeRemainder_natCast_le<br/>정수 x에서의 한쪽 상계"]
  NAT --> PRL["Data.primeRemainder_le<br/>R(x) ≤ φ(q₀)·log⁶b/m + 오차"]
  NAT --> PNT["eventually_abs_primeRemainder_exp_le<br/>둘째 컷오프 x₁에서 소수정리"]
  PRL --> STAR["star_inequality<br/>주 부등식 m·rem ≤ f·a·log⁵b"]
  STAR --> A["정리 A<br/>span_short_integralRamified_eq_top<br/>indexLe_normalizedPoincare"]
  STAR --> B["정리 B<br/>enough_forms"]
  STAR --> C["정리 C<br/>integral_forms_long"]
  A --> UB["New/UpperBound<br/>seesaw 항등식, 나눗셈, 크기"]
  B --> SP["New/Spanning<br/>2차 모멘트"]
  C --> TL["TwistedLattice.covolume_add_index_nonneg<br/>곱 공식"]
  C --> DET["New/Determinant, New/OneLift, New/Congruences<br/>행렬식의 높이, 꼬임 선택"]
```

| 깊이 | 선언 (`New.` 생략) | 파일 | 내용 |
|---|---|---|---|
| 0 | `riemannHypothesis` | `src/Main.lean` | Mathlib의 `RiemannHypothesis` |
| 1 | `zeta_zeros_on_line`, `zeros_on_line` | `New/Main` | 반평면 비소멸에서 임계선 위 영점으로 |
| 1 | `grh` | `New/Reduction/OneSidedBound` | 모든 디리클레 L-함수가 Re s > 1/2에서 0이 아님 (주지표의 s = 1 제외) |
| 2 | `LFunction_ne_zero_of_primeRemainder_le` | `New/Reduction/Zeros/Criterion` | 소수합 나머지의 한쪽 상계 ⇒ 영점 없는 반평면 |
| 2 | `eventually_primeRemainder_le_mul_rpow` | `New/Reduction/OneSidedBound` | 실수 y에서 R(y) ≤ (128 φ(q₀) + 32) y^(−1/2+ε) |
| 3 | `eventually_primeRemainder_natCast_le` | `New/Reduction/OneSidedBound` | 정수 x에서 R(x) ≤ (64 φ(q₀) + 3) x^(−1/2+6ε) |
| 4 | `Data.primeRemainder_le` | `New/Reduction/OneSidedBound` | 주 부등식을 R(x)에 대한 상계로 옮김 |
| 5 | `star_inequality` | `New/Reduction/MainInequality` | 주 부등식 m · rem ≤ f · a · log⁵ b |
| 6 | 정리 A, B, C | `New/Reduction/ShortAndEnough`, `New/Determinant/Twist/LongForms` | 아래 4절 |

깊이는 그래프 뷰어가 계산한 "최종 정리에서 몇 번 만에 도달하는가"(BFS 깊이)이다. 깊이 6까지가 약 150개 선언이고, 그 아래로는 깊이 13~16에서 단계마다 1,000개가 넘게 불어난다.

## 1. 무엇이 증명되었다고 주장하는가

`src/Statements.lean`이 Mathlib만 import해서 다섯 개의 진술을 정의하고, `src/Main.lean`이 그것을 증명한다. 저장소의 `Challenge.lean`은 같은 다섯 진술을 `sorry`로 선언하며, comparator가 `Main.lean`이 정확히 그 진술을 `propext`, `Quot.sound`, `Classical.choice` 외의 공리 없이 증명하는지 검사한다(README).

| 정리 | 진술 |
|---|---|
| `riemannHypothesis` | Mathlib의 `RiemannHypothesis` |
| `riemannZeta_eq_zero_re` | 같은 진술을 Mathlib 정의 없이 풀어 쓴 것 |
| `LFunction_ne_zero_of_half_lt_re` | 모든 디리클레 지표 χ에 대해 Re s > 1/2이면 L(χ, s) ≠ 0 (주지표의 s = 1 제외) |
| `LFunction_eq_zero_re` | 0 < Re s < 1인 L(χ, s)의 영점은 Re s = 1/2 |
| `LFunction_eq_zero_re_of_isPrimitive` | 원시 지표에 대한 특수한 경우 |

`Main.lean`의 증명은 한 줄씩이다. 예를 들어 `riemannHypothesis := New.zeta_zeros_on_line New.grh`이다. 즉 모든 무게는 `New.grh` 하나에 실려 있다.

## 2. 반평면에서 임계선으로 (`New/Main`)

`New.zeros_on_line`은 `grh`가 주는 "Re s > 1/2에 영점 없음"을 "0 < Re s < 1의 영점은 Re s = 1/2 위"로 바꾼다. 임계띠 안에서 함수방정식은 χ의 영점 s를 χ⁻¹의 영점 1 − s로 보내고, 복소켤레를 취하면 χ 자신의 영점 1 − s̄가 된다. 따라서 오른쪽 반평면에 영점이 없으면 왼쪽에도 없다. `zeta_zeros_on_line`은 법 1의 지표를 넣어 ζ에 대한 진술을 얻는다. 파일 머리말은 이 단계를 "알려진 결과"로 분류한다.

## 3. GRH를 소수합의 한쪽 상계로 환원 (`New/Reduction/Zeros`, `OneSidedBound`)

### 3.1 판정법

`New.LFunction_ne_zero_of_primeRemainder_le` (`New/Reduction/Zeros/Criterion`)

- 소수 d와 법 q에 대해 가중치 λ(n) = Λ(n)(1 − (n/d))를 n ≡ 1 (mod q)일 때만 주고, 나머지를
  R_q(x) = Σ_{n ≤ x} λ(n)(1/n − 1/x) − log x / φ(q) − c_q
  로 정의한다. 여기서 Λ는 폰 망골트 함수, (n/d)는 르장드르 기호, c_q는 R_q(x) → 0이 되게 하는 상수이다.
- **판정법**: 정해진 합동류에 속하는 모든 소수 d에 대해 eventually R_q(x) ≤ A · x^(β−1)이면 (A는 d에 의존해도 됨), 법 q의 모든 L(s, ψ)는 Re s > β에서 s ≠ 1인 영점을 갖지 않는다.
- 파일 머리말이 드는 관련 문헌: Suzuki (2024), Montgomery & Vaughan (2007, §15.1–15.2), Landau (1905). 핵심 차이는 "실수 영점이 없다"는 가정을 요구하지 않는다는 점이라고 적혀 있다.

> 해설: 상계가 **한쪽**(위쪽)뿐이라는 것이 중요하다. 계수가 부호를 갖는 디리클레 급수에서 한쪽 상계만으로도 해석적 연속과 극의 위치를 통제하는 것은 Landau 유형 논증의 전형이다. 여기서는 d로 꼬인 L-함수와 꼬이지 않은 L-함수의 영점 중복도를 비교하는 단계(`sum_entireL_orders_eq_twisted_of_primeRemainder_le`)가 이 역할을 한다.

### 3.2 한쪽 상계

β = 1/2 + ε로 판정법을 쓰려면 R_{q₀}(x) ≤ C · x^(−1/2+ε)이 필요하다. 이것을 세 단계로 얻는다 (`New/Reduction/OneSidedBound` 머리말).

1. `Data.primeRemainder_le` (깊이 4): 허용 데이터 D가 주어지면
   R_{q₀}(x) ≤ φ(q₀) · log⁶ b / m + |R_{q₀}(x₁)| + log b · |R₁(x₁)|.
   주 부등식(5절)을 m · a · #Φ_b로 나눈 것이다.
2. `eventually_abs_primeRemainder_exp_le`: 둘째 컷오프 x₁ (x^(10⁶) ≤ x₁)에서는 **소수정리**가 두 나머지를 x^(−2) 이하로 만든다. 소수정리의 증명은 `Lib/Analytic/PrimeNumberTheorem`에 있다 (Montgomery & Vaughan 2007, Cor. 11.19).
3. `eventually_primeRemainder_natCast_le` (깊이 3): log b ≤ 2x^ε, m ≥ √x인 데이터가 충분히 큰 모든 정수 x에 대해 존재하므로 (`eventually_exists_data_scales`), 위 식의 첫 항은 x^(−1/2+6ε) 크기가 된다. 결과: R(x) ≤ (64 φ(q₀) + 3) x^(−1/2+6ε).
4. `eventually_primeRemainder_le_mul_rpow` (깊이 2): 정수에서 실수 y로 옮긴다 (오차 26/y).
5. `grh` (깊이 1): ε를 0으로 보내며 판정법을 적용한다.

즉 **증명 전체의 핵심은 "m · rem ≤ f · a · log⁵ b"라는 주 부등식 하나**이고, 그 위의 모든 것은 해석적 정수론의 표준 기계이다.

## 4. 주 부등식과 세 정리 (`New/Reduction/MainInequality`)

### 4.1 무엇을 비교하는가

`New.star_inequality` (깊이 5): 데이터 D에 대해 `D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5`.

파일 머리말의 요약을 그대로 옮기면, **하나의 covolume(공부피)을 index(지수)로 보정한 양을 위아래에서 잡는다.** 대상 공간의 차원을 dim, 주량(main amount)을 mainAmount, 총 나머지를 rem이라 하면, 오차를 빼고

  mainAmount ≤ (V + 2δ) / dim ≤ mainAmount − (n / dim) · m · rem

이 성립한다. 여기서 V는 n개의 대상 형식(target form)이 만드는 격자의 공부피(그람 행렬식의 로그) 상계, δ는 그 index 상계이다. 왼쪽 부등식이 정리 C(하계), 오른쪽이 정리 A·B(상계)이고, **양변의 mainAmount가 상쇄되어** m · rem에 대한 상계만 남는다.

> 해설: "크기(size) 대 나눗셈(divisibility)" 논법이다. 어떤 격자의 행렬식을 (i) 아르키메데스 크기로 위에서, (ii) p-진 나눗셈과 곱 공식으로 아래에서 잡고 비교한다. 파일 머리말은 선행 연구로 Pritsker (2005)의 Gelfond–Schnirelman 방법, Granville & Stark (2000), Bombieri (1973), van Frankenhuijsen (2008)을 든다. 함수체의 리만 가설에 대한 Bombieri–Stepanov 논증과 같은 계열의 발상을 수체로 옮긴 것으로 읽힌다.

### 4.2 세 정리

| 정리 | Lean 이름 | 파일 | 한 줄 요약 (`INDEX.md`) | 주로 기대는 폴더 |
|---|---|---|---|---|
| A (a) 크기 | `D.span_short_integralRamified_eq_top` | `New/Reduction/ShortAndEnough` | 정규화된 푸앵카레 급수의 상이 짧은 리프트를 갖는 적분 형식들로 생성된다 | `New/UpperBound` (seesaw 항등식, 국소 나눗셈, 아르키메데스 크기) |
| A (b) 지수 | `D.indexLe_normalizedPoincare` | 같은 파일 | 그 상들의 index가 작다 | `New/UpperBound/Divisibility` |
| B 충분히 많음 | `D.enough_forms` | 같은 파일 | 적은 수의 평행이동으로 대상 형식 거의 전체를 생성한다 | `New/Spanning` (2차 모멘트, 펼치기, 베셀 함수) |
| C 하계 | `D.integral_forms_long` | `New/Determinant/Twist/LongForms` | 공부피 + 2 × index ≥ 대략 mainAmount | `New/Determinant`, `New/OneLift`, `New/Congruences` |
| 곱 공식 | `TwistedLattice.covolume_add_index_nonneg` | `New/Reduction/Lattices/TwistedLattice` | 그람 행렬식의 곱 공식: 크기는 꼬이지 않은 쪽에서, 값매김은 꼬인 쪽에서 읽음 | `New/Reduction/Lattices` |

오차의 크기 (차원당, `MainInequality` 머리말):

| 출처 | 위치 | 크기 |
|---|---|---|
| 크기 | 정리 A (a) | f a log⁴ b |
| 지수 | 정리 A (b), B | 20 log(1 + 2b²) · f a log³ b |
| 공부피 | 정리 C | 3 f a log⁴ b |

족(family)의 원소가 n ≥ dim/2개이므로 m · rem은 위 합의 두 배 이하, 그리고 그것은 f a log⁵ b 이하이다.

### 4.3 상계 쪽: 정리 A와 B

- **대상(target)**: `D.targetForms`, 유니타리 군 U(Y₀) 위의 "좋은" 대수적 모형식 공간. 그 차원이 dim = `D.targetDim`.
- **원천(source)**: `D.ramifiedSourceForms`, U(X₀) 위의 분기된 원천 형식.
- **사상**: 푸앵카레 급수 𝒫로 원천 → Y₀ 위의 형식, 중심 사영 e₀로 좋은 부분에 사영, 상수 c_B로 정규화한 것이 `D.normalizedPoincare`. 그 위에 세타 리프트 사슬 Y₀ → Y_m (`D.Θ`)을 얹는다.
- **정리 A**: `New/UpperBound/Seesaw/SeesawIdentity`의 seesaw 항등식이 "푸앵카레 상의 리프트"를 원천 위의 합성 리프트(`D.compositeLift`)와 같게 만들고, 그 합성 리프트의 유한 위치 나눗셈(`New/UpperBound/Divisibility/LocalDivisibility`)과 무한 위치 크기(`New/UpperBound/Size/ArchimedeanSize`)를 따로 잡는다. 유리수 인자 `invGainFactor`가 나눗셈을 크기로 바꾼다.
- **정리 B**: `New/Spanning/SecondMoment/SpanningTheorem`의 근사 등거리성과 2차 모멘트로, 적은 수의 평행이동만으로 대상 거의 전체가 생성됨을 보인다.

### 4.4 하계 쪽: 정리 C

`New/Determinant/Twist/LongForms` 머리말에 따르면 정리 C는 `covolume_add_index_nonneg`에 네 가지 입력을 넣어 얻는다.

1. 족을 기저로 완성하는 보조 형식 (`New/Determinant/AuxiliaryForms`)
2. 각 소수 ι마다 하나씩 고른 꼬임(twist) ξ_ι의 족 (`New/Congruences/FitTwistsExist`가 "정규" 꼬임을 공급)
3. 리프트 Θ_ξ의 단사성
4. Z(1) / Z(ξ_ι)의 높이(height) 상계. 여기서 Z(ξ) = det(Θ_ξ* Θ_ξ). 한 번의 리프트 비율은 `New/OneLift/LiftVolumeHeight`, 긴 사슬은 `New/Determinant/Chain/NormOfChain`이 인수분해한다.

`New/Congruences`는 합동, 갈루아 표현, 셀머 군, p-진 호지 이론(결정적 확장류의 리프트)을 써서 꼬임을 고르는 부분이고, 저장소에서 가장 큰 축 가운데 하나이다.

## 5. 폴더 지도

`New`는 논증의 단계, `Lib`는 Mathlib에 없는 배경 이론(문헌상 알려진 결과)이다. `Lib`는 `New`를 import하지 않는다. 폴더는 층(layer)이 아니어서 서로 양방향으로 import한다 (`GUIDE.md`).

마지막 열은 정적 분석이 찾은 "최종 정리에서 도달 가능한 선언의 비율"이다 (6절의 한계 참고).

| 폴더 | 역할 (`GUIDE.md`) | 파일 | 줄 | 선언 | 도달 |
|---|---|---|---|---|---|
| `New/Reduction` | 정리와 그 환원: 영점, 격자·높이, 데이터, 세 정리와 주 부등식 | 17 | 6,019 | 433 | 81% |
| `New/Derivatives` | 세타 함수의 도함수: 소수를 세는 나눗셈, 형식군, 적분 진공 | 23 | 12,387 | 654 | 96% |
| `New/UpperBound` | 상계: 합성 리프트, seesaw 항등식, 나눗셈, 크기 | 54 | 35,558 | 1,837 | 97% |
| `New/Spanning` | 생성: 2차 모멘트, 펼치기, 베셀 함수, 주항과 나머지항 | 90 | 58,505 | 2,758 | 94% |
| `New/Determinant` | 하계: 행렬식, 꼬임, 세타 리프트의 노름, 교환 항등식 | 32 | 21,401 | 904 | 98% |
| `New/OneLift` | 하계: 한 번의 리프트와 헤케 값, 거짓 리프트의 주기 | 24 | 17,881 | 725 | 97% |
| `New/Congruences` | 하계: 합동과 꼬임 선택, 갈루아 표현, 셀머 군 | 55 | 35,325 | 1,451 | 97% |
| `New/Appendix` | 큰 간격을 갖는 이산 계열 | 8 | 4,358 | 213 | 100% |
| `Lib/Adelic` | 아델, 보형 형식, 대각합 공식 | 53 | 27,446 | 1,737 | 91% |
| `Lib/Analytic` | 등차수열 속 소수, 소수정리 | 10 | 2,968 | 118 | 99% |
| `Lib/CM` | CM 체, Chowla–Selberg 공식 | 16 | 8,204 | 495 | 98% |
| `Lib/ClassField` | 유체론과 쌍대성 (`artin_reciprocity`) | 47 | 25,015 | 1,182 | 87% |
| `Lib/Cohomology` | ℓ-진·호지 코호몰로지 (`woods_hole`) | 30 | 22,102 | 1,022 | 94% |
| `Lib/Cyclotomic` | 원분체 위 홀수류 (`exists_length_shaOdd_le`) | 5 | 3,596 | 121 | 100% |
| `Lib/DiscreteSeries` | 이산 계열 표현 | 40 | 25,958 | 1,313 | 94% |
| `Lib/GLn`, `Lib/LocalGL` | GL_n과 국소 GL | 25 | 17,715 | 771 | 97% |
| `Lib/GaloisRep` | 고유형식의 갈루아 표현 (`sphericalCompat_std`) | 31 | 19,390 | 690 | 97% |
| `Lib/General` | 일반 보조 결과 | 70 | 27,641 | 1,760 | 92% |
| `Lib/PadicComparison`, `Lib/PadicHodge` | p-진 비교와 p-진 호지 이론 | 43 | 29,255 | 1,486 | 89% |
| `Lib/Shimura` | 시무라 다양체 (`exists_galois_rep`) | 43 | 30,665 | 1,224 | 95% |
| `Lib/SiegelWeil` | Siegel–Weil, Rallis 공식 | 24 | 14,323 | 610 | 94% |
| `Lib/Weil` | 바일 표현과 쌍대쌍 | 58 | 33,874 | 1,863 | 95% |

전체: 803개 파일, 23,381개 선언, 그중 21,954개(94%)가 최종 정리에서 도달 가능하다고 추정된다.

## 6. 그래프를 읽을 때의 한계

의존 관계는 Lean을 실행하지 않고 소스 텍스트에서 이름을 찾아 만든 **근사**이다 (`scripts/depgraph/extract.py`).

- **놓치는 간선**: 타입클래스 검색으로 찾는 인스턴스, `simp`이 이름 없이 쓰는 보조정리, 강제 변환(coercion), `to_additive`·`simps` 같은 속성이 만드는 이름. 그래서 "최종 정리까지 경로 없음"은 "안 쓰임"을 뜻하지 않는다.
- **틀릴 수 있는 간선**: 점 표기 `D.foo`는 받는 쪽의 타입을 모르므로 이름 끝부분으로 찾는다. 같은 끝 이름이 여럿이면 직접 import한 파일 쪽을 고르고, 그래도 여럿이면 버린다. 약 2만 개의 토큰이 이렇게 모호해서 버려졌다.
- 정확한 그래프는 빌드된 `.olean`에서 각 상수의 `getUsedConstants`를 읽으면 얻을 수 있다. 이번 작업 환경에서는 빌드 캐시 서버에 접근할 수 없었고 30만 줄을 처음부터 빌드하는 것은 현실적이지 않아서 정적 분석만 했다.

## 7. 용어 (`GUIDE.md` 2절 발췌)

| 용어 | Lean | 뜻 |
|---|---|---|
| 매개변수 | `Parameters` | 18480의 배수 q₀와 d ≡ q₀/2 − 1 (mod q₀)인 소수 d |
| 데이터 | `Data P` | 척도 x, x₁, b, 리프트 수 m, 계수 r, 체 E = K(ζ), 위치들의 묶음 |
| a-위치, b-위치 | `D.aPlaces`, `D.bPlaces` | E의 무한 위치 중 q₀에 대해 ≡ 1인 것, ≡ −1인 성긴 집합 (무게 b) |
| 원천 형식 | `D.SourceForm` | U(X₀) 위의 대수적 모형식 |
| 대상 형식 | `D.targetForms` | U(Y₀) 위의 좋은 형식 |
| 꼬임 | `D.Twist` | 무게 0인 U(1)의 보형 지표 (반원분) |
| 꼬인 격자 | `TwistedLattice` | 꼬임마다 하나씩 사상을 갖는 공간과 그 적분 벡터들 |
| index, 공부피 | `IndexLe`, `CovolumeLe` | 족을 적분으로 만드는 데 드는 값매김 손실, 그람 행렬식의 로그 상계 |
| 주량, 나머지 | `D.mainAmount`, `D.totalRemainder` | m·k × 한 방향의 비용, a-위치의 소수합에서 기댓값을 뺀 것 |
| seesaw | `D.seesaw_identity` | 리프트 사슬 ∘ 푸앵카레 급수 = c × 합성 리프트 |
| 높이 | `HeightLe` | 각 ι: ℂ ≃ ℚ̄_ℓ마다 하나씩 있는 수의 족의 산술적 높이 상계 |

## 참고 문헌

저장소 파일이 인용한 문헌이다. 원문은 확인하지 않았고 저장소의 인용을 그대로 옮겼다 (재인용).

- Bombieri, E. (1973). Counting points on curves over finite fields (d'après S. A. Stepanov). *Séminaire Bourbaki*, exposé 430. 출처: `src/New/Reduction/MainInequality.lean` 머리말.
- Granville, A., & Stark, H. M. (2000). ABC implies no "Siegel zeros" for L-functions of characters with negative discriminant. *Inventiones Mathematicae, 139*, 509–523. 출처: 같은 파일.
- Landau, E. (1905). Über einen Satz von Tschebyschef. *Mathematische Annalen, 61*, 527–550. 출처: `src/New/Reduction/Zeros/Criterion.lean`.
- Montgomery, H. L., & Vaughan, R. C. (2007). *Multiplicative number theory I: Classical theory*. Cambridge University Press. 출처: `INDEX.md`, `Criterion.lean`.
- Pritsker, I. E. (2005). The Gelfond–Schnirelman method in prime number theory. *Canadian Journal of Mathematics, 57*(5), 1080–1101. 출처: `MainInequality.lean`.
- Suzuki, M. (2024). *On variants of Chebyshev's conjecture* (arXiv:2411.07436). https://arxiv.org/abs/2411.07436 . 출처: `Criterion.lean`.
- van Frankenhuijsen, M. (2008). The Riemann hypothesis for function fields over a finite field. 출처: `MainInequality.lean` (저장소에 수록처 표기 없음).

권호·쪽수는 요약자가 기억으로 보충한 것이라 **불확실**하다. 확인하려면 각 저널 사이트나 MathSciNet에서 제목으로 검색하면 된다.
