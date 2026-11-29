# 의존성 그래프 뷰어

`index.html`을 브라우저로 열면 된다 (`data.js`와 `src/` 폴더가 같은 곳에 있어야 한다). 서버는 필요 없고, 그래프 라이브러리(cytoscape.js, dagre, fcose)는 CDN에서 받으므로 인터넷 연결이 필요하다.

증명의 큰 줄기를 글로 읽으려면 [`../overview.md`](../overview.md)를 먼저 보면 된다.

## 세 가지 보기

| 탭 | 노드 | 간선 | 용도 |
|---|---|---|---|
| 척추 | 최종 정리에서 도달하는 선언 (처음엔 약 90개) | 나무 간선: 각 선언을 처음 발견한 선언에 매단다 | 증명의 주 경로를 가운데 굵은 줄기로, 나머지를 좌우 곁가지로 |
| 폴더 | `New/Reduction`, `Lib/Weil` 같은 폴더 27개 | 폴더 사이 import 수 (굵기) | 전체 구조 |
| 모듈 | `.lean` 파일 803개 | import (기본: 추이적 축약) | 파일 수준의 흐름. 폴더별로 거를 수 있음 |
| 선언 | theorem, lemma, def … | A → B: A의 진술이나 증명이 B를 이름으로 부름 | 루트(기본 `riemannHypothesis`)에서 정한 깊이까지 |

- 척추 보기의 줄기는 `extract.py --spine`으로 손으로 정한 주 경로(`riemannHypothesis` → `grh` → 한쪽 상계 → `Data.primeRemainder_le` → `star_inequality`)이고, `--major`가 정리 A·B·C와 핵심 입력을 굵은 가지로 정한다. 나머지 선언은 이 줄기와 가지에서 시작한 너비 우선 탐색이 처음 도달한 선언에 매달린다. 그래서 각 선언은 한 군데에만 보이고, "▸N"은 그 가지에 매달린 선언 수이지 전체 의존 수가 아니다. 더블클릭으로 펼치고 접으며, 한 번에 큰 가지 8개씩 보이고 "+N개 더"를 누르면 20개씩 늘어난다.
- 선언을 클릭하면 docstring, 진술과 함께 **Lean 소스 전문**이 줄 번호와 문법 강조로 나온다. "패널 넓게"로 코드 영역을 넓힐 수 있다. 소스는 폴더별 파일(`src/<폴더>.js`, 합계 약 37MB)로 나뉘어 있고 처음 클릭할 때 그 폴더 것만 불러온다.
- 선언 보기의 실선은 진술에서, 점선은 증명에서만 쓰인 의존이다.
- 노드를 클릭하면 오른쪽에 docstring, 진술, 소스 링크, 쓰는 선언과 쓰이는 선언 목록이 나온다.
- 더블클릭하면 그 노드에서 한 단계 더 펼친다. "여기를 루트로"는 그 선언에서 새로 시작한다.
- "방향"을 "이것을 쓰는 것 ↑"으로 바꾸면 거꾸로, 그 선언을 쓰는 쪽을 따라간다.
- 검색창은 23,381개 선언과 803개 모듈을 모두 찾는다. 결과를 고르면 그 선언이 루트가 된다.
- 주소의 `#decl=New.star_inequality&depth=3`처럼 루트와 깊이가 남으므로 링크로 공유할 수 있다.

## 다시 만들기

```
python3 scripts/depgraph/extract.py            # docs/depgraph/data.js 생성 (10초 안팎)
python3 scripts/depgraph/extract.py --json out.json   # 평문 JSON도 함께
```

Python 3.9 이상, 표준 라이브러리만 쓴다. Lean 툴체인은 필요 없다.

## 어떻게 만드는가

`extract.py`는 `src/`의 소스를 텍스트로 읽는다.

1. 주석과 문자열을 지우되 `/-- … -/` docstring과 `/-! … -/` 머리말은 따로 보관한다.
2. `import` 줄로 모듈 그래프를 만들고, 추이적 축약(다른 경로로 이미 이어지는 import를 빼는 것)도 계산한다.
3. 첫 열에서 시작하는 명령마다 `namespace`, `section`, `end`, `open`을 추적하고, 선언(`theorem`, `lemma`, `def`, `abbrev`, `instance`, `structure`, `class`, `inductive` …)의 전체 이름, 진술(`:=` 앞), 본문을 나눈다. 구조체의 필드와 생성자도 이름으로 등록한다.
4. 진술과 본문의 식별자를 Lean의 이름 해석 규칙에 가깝게 해석한다: 현재 namespace와 그 상위, 선언 이름 자체의 namespace, `open`한 namespace, `_root_`.
5. 점 표기 `D.foo`, `h.foo.bar`, `.foo`는 받는 쪽의 타입을 모르므로 이름 끝부분으로 찾는다. import 범위 안에서 하나로 정해질 때만 간선을 만들고, 여럿이면 직접 import한 파일 쪽을 고르며, 그래도 여럿이면 버린다.

### 한계

- 인스턴스, `simp`이 이름 없이 쓰는 보조정리, 강제 변환, 속성이 만드는 이름은 보이지 않는다. "최종 정리까지 경로 없음"은 "쓰이지 않음"과 다르다.
- 점 표기 해석은 추정이라 틀린 간선이 있을 수 있다.
- 정확한 그래프가 필요하면 `lake exe cache get && lake build` 후, Lean 메타프로그램으로 환경의 각 상수에 `ConstantInfo.getUsedConstants`를 적용해 같은 형식의 JSON을 만들면 된다. 이 PR에는 포함하지 않았다 (작업 환경에서 빌드 캐시에 접근할 수 없어 검증할 수 없었다).

## 데이터 형식

`data.js`는 `window.DEPGRAPH = {meta, modules, decls}`이고, `src/<폴더>.js`는 `window.DEPGRAPH_CHUNK(폴더, {선언 번호: [진술, docstring, 소스, 소스 시작 행]})`이다.

- `modules[k]`: `n` 이름, `t` 머리말 제목, `l` 줄 수, `i` import (모듈 번호), `ir` 추이적 축약 후 import, `x` 외부 패키지, `r` 최종 정리에 쓰이는지
- `decls[k]`: `n` 전체 이름, `k` 종류, `m` 모듈 번호, `ln` 줄, `ds` 진술에서 쓰는 선언, `dp` 증명에서만 쓰는 선언, `u` 이것을 쓰는 선언 수, `r` 최종 정리에서 도달 가능, `dep` BFS 깊이, `tp` 척추 나무의 부모, `ts` 척추 나무에서 그 가지의 크기, `p` private
