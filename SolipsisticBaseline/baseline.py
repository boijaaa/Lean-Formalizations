"""Solipsistic Baseline　boijaaa の Lean だけを基準に、ほかの Lean の書き方がどれだけ近いかを 0〜100 で返す。

    python baseline.py score フォルダー [名前]      1つのフォルダーを採点する
    python baseline.py reference EEのフォルダー      基準を作り直して reference.json と照合する
    python baseline.py check                         results.csv の点を、件数から計算し直して照合する

Python 3.11 以上の標準ライブラリだけを使う。Lean は実行しない。文字の形だけを数える。
"""
import collections, csv, glob, json, os, re, sys
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
WORDS = r'(?:private |protected |noncomputable |partial |unsafe |local |public )*'
KINDS = r'theorem|lemma|def|abbrev|structure|instance|class|inductive'
START = re.compile(rf'^(?=(?:@\[[^\n]*\]\s*)?{WORDS}(?:{KINDS})\b)', re.M)
HEAD = re.compile(rf'(?:@\[[^\n]*\]\s*)?{WORDS}({KINDS})\s+([^\s:({{\[]+)')
TAIL = re.compile(r'\n(?:end|namespace|section|open|variable|#print|#eval|#guard|set_option)\b')

# 試す　2以上の数が入った文を、計算だけで確かめる定理
CALC = re.compile(r'^:=\s*(by\s+)?(\(?by\s+)?(native_)?(decide|norm_num|simp_arith|rfl)\b[^a-z]*$')
NUMBER = re.compile(r'(?<![\w₀-₉.])([2-9]|\d{2,})(?!\w)')
# 限界　結論に否定が入るか、名前が「ない・足りない・最短」などになっている定理
DENY = re.compile(r'¬|\bFalse\b|∄')
LIMIT = re.compile(r'(?:^|[_.])(?:no|not|fails?|cannot|never|blind|impossible|insufficient|lower|shortest|minimum|minimal|'
                   r'optimal|needs?|missing|collision|clash|unsound|counterexample)(?:_|\d|$)|(?:NotExist|Impossible|Counterexample)')

KEYS = ('files', 'theorems', 'try', 'limit', 'words', 'definitions', 'promises')


def cut(body):
    """宣言を、文と証明(定義なら中身)に分ける。"""
    depth = 0
    for i, c in enumerate(body):
        if c in '([{⟨':
            depth += 1
        elif c in ')]}⟩':
            depth -= 1
        elif depth <= 0 and (body.startswith(':=', i) or re.match(r'\n\s+\| ', body[i:i + 12])
                             or (body.startswith('where', i) and body[i - 1:i].isspace())):
            return body[:i], body[i:]
    return body, ''


def conclusion(statement):
    depth = 0
    for i, c in enumerate(statement):
        if c in '([{⟨':
            depth += 1
        elif c in ')]}⟩':
            depth -= 1
        elif c == ':' and depth == 0:
            return statement[i + 1:]
    return ''


def count(path):
    with open(path, encoding='utf-8', errors='replace') as f:
        raw = f.read()
    n = collections.Counter(files=1)
    notes = [c for c in re.findall(r'/-.*?-/', raw, re.S) if not re.search(r'Copyright|Released under', c)]
    text = re.sub(r'/-.*?-/', '', raw, flags=re.S)
    notes += re.findall(r'--[^\n]*', text)
    text = re.sub(r'--[^\n]*', '', text)
    n['words'] += sum(len(re.sub(r'\s', '', c)) for c in notes)
    for part in START.split(text):
        m = HEAD.match(part)
        if not m:
            continue
        statement, rest = cut(TAIL.split(part[m.end():])[0])
        if m[1] in ('theorem', 'lemma'):
            goal = conclusion(statement)
            n['theorems'] += 1
            n['try'] += bool(CALC.match(re.sub(r'\s+', ' ', rest).strip()) and NUMBER.search(goal))
            n['limit'] += bool(DENY.search(goal) or LIMIT.search(m[2]))
        else:
            n['definitions'] += 1
            n['promises'] += bool(re.search(r':\s*Prop\s*$', statement.strip()))
    return n


def total(paths):
    out = collections.Counter({k: 0 for k in KEYS})
    with Pool() as pool:
        for n in pool.imap_unordered(count, paths, chunksize=50):
            out.update(n)
    return out


def lean(folder):
    return sorted(p for p in glob.glob(folder + '/**/*.lean', recursive=True)
                  if os.sep + '.lake' + os.sep not in p and os.path.isfile(p))


def rates(n):
    t, d = max(1, n['theorems']), max(1, n['definitions'])
    return [100 * n['try'] / t, 100 * n['limit'] / t, n['words'] / t, 100 * n['promises'] / d]


def score(rate, ref):
    """試す・限界・説明は基準に届けば100。先置きは基準以下なら100で、多いほど下がる。4つの平均が点。"""
    parts = [min(1, rate[i] / ref[i]) for i in range(3)] + [min(1, ref[3] / max(rate[3], 1e-9))]
    return [round(100 * x) for x in parts], round(25 * sum(parts))


def sources(ee):
    """基準にする Lean。Claude が書いた分と、GPT が書いた分。"""
    x, y = os.path.join(ee, 'experiments'), os.path.dirname(HERE)
    claude = [p for d in ('v09*', 'v11*', 'v12*') for p in glob.glob(f'{x}/{d}/**/*.lean', recursive=True)]
    claude += glob.glob(f'{x}/v13*/one*.lean') + glob.glob(f'{x}/v14*/*.lean')
    gpt = glob.glob(f'{x}/v15*/lean/**/*.lean', recursive=True)
    gpt += [p for d in ('FiveLaws', 'AionIntervention', 'MultipleSolutions', 'EarlySignals') for p in glob.glob(f'{y}/{d}/*.lean')]
    return claude, gpt


def load():
    with open(os.path.join(HERE, 'reference.json'), encoding='utf-8') as f:
        return json.load(f)


def reference(ee):
    a, b = (total(p) for p in sources(ee))
    whole = a + b
    return {'claude': {k: a[k] for k in KEYS}, 'gpt': {k: b[k] for k in KEYS}, 'all': {k: whole[k] for k in KEYS}}


def show(name, n, ref):
    parts, point = score(rates(n), ref)
    print(f'{name}　{point}点　試す {parts[0]}　限界 {parts[1]}　説明 {parts[2]}　先置き {parts[3]}　(定理 {n["theorems"]:,})')


def main(args):
    if args[:1] == ['score'] and len(args) in (2, 3):
        paths = lean(args[1])
        if not paths:
            sys.exit('.lean ファイルが見つかりません')
        show(args[2] if len(args) == 3 else os.path.basename(os.path.normpath(args[1])), total(paths), rates(load()['all']))
    elif args[:1] == ['reference'] and len(args) == 2:
        new, old = reference(args[1]), load()
        for k in ('claude', 'gpt', 'all'):
            if new[k] != old[k]:
                sys.exit(f'{k} の件数が違います\n保存 {old[k]}\n今回 {new[k]}')
        print('基準の件数は reference.json と一致')
    elif args == ['check']:
        ref = load()
        with open(os.path.join(HERE, 'results.csv'), encoding='utf-8', newline='') as f:
            for row in csv.DictReader(f):
                n = {k: int(row[k]) for k in KEYS}
                parts, point = score(rates(n), rates(ref['all']))
                if [*map(str, parts), str(point)] != [row[k] for k in ('s_try', 's_limit', 's_words', 's_promises', 'score')]:
                    sys.exit(f'{row["name"]} の点が合いません')
        a, b = rates(ref['claude']), rates(ref['gpt'])
        print('results.csv の点は、件数からの計算と一致')
        print('Claude の分を基準に GPT の分を採点', score(b, a), '　逆向き', score(a, b))
    else:
        sys.exit(__doc__)


if __name__ == '__main__':
    main(sys.argv[1:])
