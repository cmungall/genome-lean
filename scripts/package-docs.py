"""Assemble the generated API and tutorial HTML, and check tutorial links."""

from html.parser import HTMLParser
from pathlib import Path
import shutil
from urllib.parse import unquote, urljoin, urlsplit


ROOT = Path(__file__).resolve().parent.parent
BUILD = ROOT / ".lake" / "docbuild"
SITE = ROOT / ".lake" / "site"


class Links(HTMLParser):
    def __init__(self):
        super().__init__()
        self.targets = []
        self.base = None

    def handle_starttag(self, tag, attrs):
        if tag == "base":
            if self.base is None:
                self.base = dict(attrs).get("href")
            return
        for name, value in attrs:
            if name in ("href", "src") and value:
                self.targets.append(value)


def main():
    sources = {
        "api": BUILD / "doc",
        "tutorials": BUILD / "tutorials" / "html-multi",
    }
    for source in sources.values():
        if not (source / "index.html").is_file():
            raise SystemExit(f"Missing generated documentation: {source}")

    # Refresh only this generated site, so removed pages cannot remain published.
    if SITE.is_symlink():
        raise SystemExit(f"Refusing to replace a symlink: {SITE}")
    if SITE.exists():
        shutil.rmtree(SITE)
    SITE.mkdir(parents=True)
    for name, source in sources.items():
        shutil.copytree(source, SITE / name)

    (SITE / "index.html").write_text(
        '<!doctype html><html lang="en"><head><meta charset="utf-8">'
        '<meta name="viewport" content="width=device-width, initial-scale=1">'
        '<meta http-equiv="refresh" content="0; url=tutorials/">'
        '<title>GenomeLean documentation</title></head><body>'
        '<h1>GenomeLean documentation</h1>'
        '<p><a href="tutorials/">Start the checked tutorials</a></p>'
        '<p><a href="api/">Browse the API reference</a></p>'
        '</body></html>\n', encoding="utf-8"
    )

    pages = [SITE / "index.html", *sorted((SITE / "tutorials").rglob("*.html"))]
    broken = []
    for page in pages:
        parser = Links()
        parser.feed(page.read_text(encoding="utf-8"))
        page_url = "https://documentation.invalid/" + page.relative_to(SITE).as_posix()
        base_url = urljoin(page_url, parser.base or "")
        for link in parser.targets:
            url = urlsplit(urljoin(base_url, link))
            if url.scheme != "https" or url.netloc != "documentation.invalid":
                continue
            target = SITE / unquote(url.path.lstrip("/"))
            if not target.exists():
                broken.append(f"{page.relative_to(SITE)}: {link}")
    if broken:
        raise SystemExit("Broken documentation links:\n" + "\n".join(broken))

    print(f"Documentation ready in {SITE}; checked local links in {len(pages)} pages.")


if __name__ == "__main__":
    main()
